module

public import Lean.Meta.Basic
import Lean.Util.FoldConsts
import Lean.PrivateName

/-!
# Fingerprints of goals and tactics

`Expr.hash` can't be used: it has 32 bits, and it depends on the numbers of free variables and metavariables, which
change between runs. The fingerprint of a closed statement depends only on its structure and its constants' names.
Equal fingerprints of different statements cost a failed replay, not a wrong proof, because the kernel checks it.
-/

namespace Loial
open Lean

/-- Two hashes with different seeds. -/
public structure Fingerprint where
  first : UInt64
  second : UInt64
  deriving BEq, Hashable, Inhabited

private def seeded (tag : UInt64) : Fingerprint :=
  ⟨mixHash 0x9e3779b97f4a7c15 tag, mixHash 0xc2b2ae3d27d4eb4f tag⟩

public def Fingerprint.mix (left right : Fingerprint) : Fingerprint :=
  -- The second hash also gets a part of the first, so that the two don't collide together.
  ⟨mixHash left.first right.first, mixHash (left.second + left.first) right.second⟩

public def fingerprintText (text : String) : Fingerprint :=
  text.toUTF8.foldl (init := seeded 1) fun hash byte => hash.mix (seeded byte.toUInt64)

private def hexDigits (number : UInt64) : String :=
  let digits := String.ofList (Nat.toDigits 16 number.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

public def Fingerprint.text (hash : Fingerprint) : String :=
  hexDigits hash.first ++ hexDigits hash.second

public instance : ToString Fingerprint := ⟨Fingerprint.text⟩

public structure State where
  /-- By address, so that shared parts are visited once. -/
  seen : Std.HashMap USize Fingerprint := {}
  constants : NameMap Fingerprint := {}

/-- How a constant is found. -/
public abbrev FindConstant := Name → Option ConstantInfo

public abbrev FingerprintM := StateT State (ReaderT FindConstant Id)

/-- Whether Lean has made up a part of the name. The mark of private names doesn't count. -/
public def hasMadeUpName (name : Name) : Bool :=
  isMadeUp (privateToUserName name)
where
  isMadeUp : Name → Bool
    | .anonymous => false
    | name@(.str parent _) | name@(.num parent _) => name.isInternalDetail || isMadeUp parent

private partial def ofLevel : Level → Fingerprint
  | .zero => seeded 10
  | .succ level => (seeded 11).mix (ofLevel level)
  | .max left right => (seeded 12).mix (ofLevel left) |>.mix (ofLevel right)
  | .imax left right => (seeded 13).mix (ofLevel left) |>.mix (ofLevel right)
  | .param name => (seeded 14).mix (fingerprintText name.toString)
  | .mvar _ => seeded 15

private unsafe def ofExprUnsafe (e : Expr) : FingerprintM Fingerprint := do
  let address := ptrAddrUnsafe e
  if let some known := (← get).seen[address]? then
    return known
  let result ← match e with
    | .bvar index => pure <| (seeded 20).mix (seeded index.toUInt64)
    | .sort level => pure <| (seeded 21).mix (ofLevel level)
    | .const name levels => do pure <| levels.foldl (·.mix <| ofLevel ·) (← ofConstant name)
    | .app function argument => do pure <| (seeded 22).mix (← ofExprUnsafe function) |>.mix (← ofExprUnsafe argument)
    | .lam name type body info => do pure <| (← binder 23 name type body).mix (seeded info.toUInt64)
    | .forallE name type body info => do pure <| (← binder 24 name type body).mix (seeded info.toUInt64)
    | .letE name type value body _ => do pure <| (← binder 25 name type body).mix (← ofExprUnsafe value)
    | .lit (.natVal number) => pure <| (seeded 26).mix (fingerprintText (toString number))
    | .lit (.strVal text) => pure <| (seeded 27).mix (fingerprintText text)
    | .proj type index value => do pure <| (← ofConstant type).mix (seeded index.toUInt64) |>.mix (← ofExprUnsafe value)
    | .mdata _ inner => ofExprUnsafe inner
    -- Statements are closed before they get here.
    | .fvar _ | .mvar _ => pure <| seeded 28
  modify fun s => { s with seen := s.seen.insert address result }
  return result
where
  /-- Names of arguments count, because `f (x := 1)` uses them. -/
  binder (tag : UInt64) (name : Name) (type body : Expr) : FingerprintM Fingerprint :=
    return (seeded tag).mix (fingerprintText name.eraseMacroScopes.toString) |>.mix (← ofExprUnsafe type)
      |>.mix (← ofExprUnsafe body)
  /-- Names that Lean has made up, such as `match_1`, can change when something is added before them. -/
  ofConstant (name : Name) : FingerprintM Fingerprint := do
    if !hasMadeUpName name then
      return fingerprintText name.toString
    if let some known := (← get).constants.find? name then
      return known
    let some info := (← read) name | return fingerprintText name.toString
    -- For constants that contain themselves.
    modify fun s => { s with constants := s.constants.insert name (seeded 29) }
    let mut result ← ofExprUnsafe info.type
    match info with
    | .defnInfo { value, .. } | .opaqueInfo { value, .. } => result := result.mix (← ofExprUnsafe value)
    | .inductInfo { ctors, .. } =>
      for constructor in ctors do
        result := result.mix (← ofConstant constructor)
    -- A proof's content doesn't matter for a statement that contains it.
    | _ => pure ()
    modify fun s => { s with constants := s.constants.insert name result }
    return result

public def fingerprintExprM (e : Expr) : FingerprintM Fingerprint :=
  unsafe ofExprUnsafe e

/-- The fingerprint of a closed expression without metavariables. -/
public def fingerprintExpr (env : Environment) (e : Expr) : Fingerprint :=
  (fingerprintExprM e).run' {} |>.run env.find?

/-- The fingerprint of a goal, closed over its variables, whose names a tactic can use. -/
public def fingerprintGoal (env : Environment) (statement : Expr) (names : Array String) : Fingerprint :=
  names.foldl (fun print name => print.mix (fingerprintText name)) (fingerprintExpr env statement)

/--
What a declaration says: its statement, and for a definition also its value. A theorem's proof isn't part of it.
-/
public def fingerprintConstant (info : ConstantInfo) : FingerprintM Fingerprint := do
  let kind : UInt64 := match info with
    | .axiomInfo _ => 60 | .defnInfo _ => 61 | .thmInfo _ => 62 | .opaqueInfo _ => 63
    | .quotInfo _ => 64 | .inductInfo _ => 65 | .ctorInfo _ => 66 | .recInfo _ => 67
  let levels := info.levelParams.foldl (·.mix <| fingerprintText ·.toString) (seeded kind)
  let statement := levels.mix (← fingerprintExprM info.type)
  match info with
  | .defnInfo definition =>
    let safety : UInt64 := match definition.safety with | .safe => 70 | .unsafe => 71 | .partial => 72
    return statement.mix (seeded safety) |>.mix (← fingerprintExprM definition.value)
  | .opaqueInfo definition => return statement.mix (← fingerprintExprM definition.value)
  | _ => return if info.isUnsafe then statement.mix (seeded 71) else statement

/-- The fingerprint of a tactic: its words and symbols, without spaces and comments. -/
public partial def fingerprintSyntax : Syntax → Fingerprint
  | .missing => seeded 40
  | .atom _ value => (seeded 41).mix (fingerprintText value)
  | .ident _ _ name _ => (seeded 42).mix (fingerprintText name.eraseMacroScopes.toString)
  | .node _ kind arguments => arguments.foldl (·.mix <| fingerprintSyntax ·) ((seeded 43).mix (fingerprintText kind.toString))

/-- All names in a text, as they are written. -/
public partial def namesIn : Syntax → Array Name
  | .ident _ _ name _ => #[name.eraseMacroScopes]
  | .node _ _ arguments => arguments.flatMap namesIn
  | _ => #[]

end Loial
