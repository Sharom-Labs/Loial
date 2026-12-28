module

public import Lean.Meta.Basic
import Lean.Util.FoldConsts
import Lean.PrivateName
import LoialWorker.Versions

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

/--
The fingerprint of a tactic: its words and symbols, without spaces and comments. The names of local syntax have a part that
says in which file and command it is, and that doesn't count.
-/
public partial def fingerprintSyntax : Syntax → Fingerprint
  | .missing => seeded 40
  | .atom _ value => (seeded 41).mix (fingerprintText value)
  | .ident _ _ name _ => (seeded 42).mix (fingerprintText name.eraseMacroScopes.toString)
  | .node _ kind arguments => arguments.foldl (·.mix <| fingerprintSyntax ·) ((seeded 43).mix (fingerprintText (privateToUserName kind.eraseMacroScopes).toString))

/-- The syntax, macros, and elaborators that a file imports. -/
public structure ImportedSyntax where
  /-- What matters for every block. -/
  public everywhere : Fingerprint := fingerprintText ""
  /-- What matters for blocks with syntax of a kind, from modules of the project. -/
  public ofKinds : Std.HashMap Name Fingerprint := {}
  /-- Whether a module belongs to the project. -/
  public isOwn : Name → Bool := fun _ => false
  /-- What a module of a dependency was made from. -/
  public originOf : Name → IO String := fun _ => pure ""
  deriving Inhabited

public structure State where
  /-- By address, so that shared parts are visited once. -/
  seen : Std.HashMap USize Fingerprint := {}
  constants : NameMap Fingerprint := {}
  /-- For code that only runs. `have` and notes in terms make no difference to it, but a tactic can see them. -/
  isCode : Bool := false
  /--
  Names that are private to this file count without the file, for recordings, whose proofs the kernel checks again.
  Everything else has to tell private constants of different files apart.
  -/
  movable : Option Name := none

/-- A name without the file, if it is private to this one. -/
public def nameWithoutFile (file name : Name) : Name :=
  let known := privateToUserName name
  if isPrivateName name && mkPrivateNameCore file known == name then known else name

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

private def ofNote (key : Name) (value : DataValue) : Fingerprint :=
  let value := match value with
    | .ofSyntax stx => fingerprintSyntax stx
    | .ofName name => fingerprintText name.eraseMacroScopes.toString
    | .ofString text => fingerprintText text
    | .ofBool value => fingerprintText (toString value)
    | .ofNat value => fingerprintText (toString value)
    | .ofInt value => fingerprintText (toString value)
  (fingerprintText key.toString).mix value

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
    | .letE name type value body isHave => do
      let print := (← binder 25 name type body).mix (← ofExprUnsafe value)
      pure <| if isHave && !(← get).isCode then print.mix (seeded 30) else print
    | .lit literal => pure <| match valueOfLiteral literal with
      | .number number => (seeded 26).mix (fingerprintText (toString number))
      | .text text => (seeded 27).mix (fingerprintText text)
      | .bytes bytes => bytes.foldl (init := (seeded 32).mix (seeded bytes.size.toUInt64)) (·.mix <| seeded ·.toUInt64)
    | .proj type index value => do pure <| (← ofConstant type).mix (seeded index.toUInt64) |>.mix (← ofExprUnsafe value)
    | .mdata notes inner => do
      let print ← ofExprUnsafe inner
      pure <| if (← get).isCode then print
        else notes.entries.foldl (init := print.mix (seeded 31)) fun print (key, value) => print.mix (ofNote key value)
    -- Statements are closed before they get here.
    | .fvar _ | .mvar _ => pure <| seeded 28
  modify fun s => { s with seen := s.seen.insert address result }
  return result
where
  shown (name : Name) : FingerprintM Name :=
    return (← get).movable.elim name (nameWithoutFile · name)
  /-- Names of arguments count, because `f (x := 1)` uses them. -/
  binder (tag : UInt64) (name : Name) (type body : Expr) : FingerprintM Fingerprint :=
    return (seeded tag).mix (fingerprintText name.eraseMacroScopes.toString) |>.mix (← ofExprUnsafe type)
      |>.mix (← ofExprUnsafe body)
  /-- Names that Lean has made up, such as `match_1`, can change when something is added before them. -/
  ofConstant (name : Name) : FingerprintM Fingerprint := do
    if !hasMadeUpName name then
      return fingerprintText (← shown name).toString
    if let some known := (← get).constants.find? name then
      return known
    let some info := (← read) name | return fingerprintText (← shown name).toString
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
public def fingerprintExpr (env : Environment) (e : Expr) (movable : Option Name := none) : Fingerprint :=
  (fingerprintExprM e).run' { movable } |>.run env.find?

/-- How a constant can be used: its type, and the order of its universe parameters, as in `f.{0, 1}`. -/
public def fingerprintUse (env : Environment) (levels : List Name) (type : Expr) : Fingerprint :=
  levels.foldl (·.mix <| fingerprintText ·.toString) (fingerprintExpr env type env.mainModule)

/--
Whether two terms from versions of a file are the same for a tactic. `==` ignores names and kinds of variables. `equal`
compares also the numbers in the names that Lean has made up, and these change with the text above.
-/
public def isSameTerm (env : Environment) (left right : Expr) : Bool :=
  left == right && (left.equal right || fingerprintExpr env left == fingerprintExpr env right)

/-- The fingerprint of a goal, closed over its variables, whose names a tactic can use. -/
public def fingerprintGoal (env : Environment) (statement : Expr) (names : Array String) : Fingerprint :=
  names.foldl (fun print name => print.mix (fingerprintText name)) (fingerprintExpr env statement env.mainModule)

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
  | .inductInfo { ctors, .. } =>
    if (← get).isCode then
      return if info.isUnsafe then statement.mix (seeded 71) else statement
    let mut print := if info.isUnsafe then statement.mix (seeded 71) else statement
    for constructor in ctors do
      if let some info := (← read) constructor then
        print := print.mix (fingerprintText constructor.toString) |>.mix (← fingerprintExprM info.type)
    return print
  | .defnInfo definition =>
    let safety : UInt64 := match definition.safety with | .safe => 70 | .unsafe => 71 | .partial => 72
    return statement.mix (seeded safety) |>.mix (← fingerprintExprM definition.value)
  | .opaqueInfo definition => return statement.mix (← fingerprintExprM definition.value)
  | _ => return if info.isUnsafe then statement.mix (seeded 71) else statement

/-- All names in a text, as they are written. -/
public partial def namesIn : Syntax → Array Name
  | .ident _ _ name _ => #[name.eraseMacroScopes]
  | .node _ _ arguments => arguments.flatMap namesIn
  | _ => #[]

end Loial
