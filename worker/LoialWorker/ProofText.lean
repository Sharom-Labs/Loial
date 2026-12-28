module

public import Lean.Expr
public import Lean.Data.Json
import LoialWorker.Versions

/-!
# Finished proofs as text

A proof is an array of nodes, in which every node refers only to earlier ones. Shared parts are written once, which
keeps large proofs from growing without limit.
-/

namespace Loial
open Lean

private structure Writer where
  nodes : Array Json := #[]
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  expressions : Std.HashMap Expr Nat := {}

private abbrev WriteM := StateT Writer (Except String)

private def add (node : Array Json) : WriteM Nat :=
  modifyGet fun s => (s.nodes.size, { s with nodes := s.nodes.push (.arr node) })

private partial def writeName (name : Name) : WriteM Nat := do
  if let some known := (← get).names[name]? then
    return known
  let position ← match name with
    | .anonymous => add #["anonymous"]
    | .str parent text => do add #["string", ← writeName parent, text]
    | .num parent number => do add #["number", ← writeName parent, number]
  modify fun s => { s with names := s.names.insert name position }
  return position

private partial def writeLevel (level : Level) : WriteM Nat := do
  if let some known := (← get).levels[level]? then
    return known
  let position ← match level with
    | .zero => add #["zero"]
    | .succ inner => do add #["succ", ← writeLevel inner]
    | .max left right => do add #["max", ← writeLevel left, ← writeLevel right]
    | .imax left right => do add #["imax", ← writeLevel left, ← writeLevel right]
    | .param name => do add #["param", ← writeName name]
    | .mvar _ => throw "the proof has an open universe level"
  modify fun s => { s with levels := s.levels.insert level position }
  return position

private def binderInfoNumber : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

private def binderInfoOfNumber : Nat → BinderInfo
  | 1 => .implicit | 2 => .strictImplicit | 3 => .instImplicit | _ => .default

private partial def writeExpr (e : Expr) : WriteM Nat := do
  if let some known := (← get).expressions[e]? then
    return known
  let position ← match e with
    | .bvar index => add #["bvar", index]
    | .sort level => do add #["sort", ← writeLevel level]
    | .const name levels => do
      let levels ← levels.toArray.mapM fun level => return toJson (← writeLevel level)
      add #["const", ← writeName name, .arr levels]
    | .app function argument => do add #["app", ← writeExpr function, ← writeExpr argument]
    | .lam name type body info => do
      add #["lam", ← writeName name, ← writeExpr type, ← writeExpr body, binderInfoNumber info]
    | .forallE name type body info => do
      add #["forall", ← writeName name, ← writeExpr type, ← writeExpr body, binderInfoNumber info]
    | .letE name type value body nonDep => do
      add #["let", ← writeName name, ← writeExpr type, ← writeExpr value, ← writeExpr body, nonDep]
    | .lit literal => match valueOfLiteral literal with
      | .number number => add #["nat", toString number]
      | .text text => add #["text", text]
      | .bytes bytes => add #["bytes", .arr (bytes.data.map fun byte => toJson byte.toNat)]
    | .proj type index value => do add #["proj", ← writeName type, index, ← writeExpr value]
    -- Notes for messages and later tactics. A finished proof doesn't need them.
    | .mdata _ inner => writeExpr inner
    | .fvar _ | .mvar _ => throw "the proof isn't closed"
  modify fun s => { s with expressions := s.expressions.insert e position }
  return position

public def proofToText (proof : Expr) : Except String String := do
  let (_, writer) ← (writeExpr proof).run {}
  return (Json.arr writer.nodes).compress

private inductive Node where
  | name (value : Name)
  | level (value : Level)
  | expression (value : Expr)

public def proofOfText (text : String) : Except String Expr := do
  let nodes ← (← Json.parse text).getArr?
  let mut read : Array Node := #[]
  for node in nodes do
    let node ← node.getArr?
    let done := read
    let field (position : Nat) : Except String Json := (node[position]?.map .ok).getD (.error "a node is too short")
    let earlier (position : Nat) : Except String Node := do
      let some node := done[← (← field position).getNat?]? | throw "a node refers to a later one"
      return node
    let name (position : Nat) := do
      let .name value ← earlier position | throw "a name is missing"
      return value
    let level (position : Nat) := do
      let .level value ← earlier position | throw "a universe level is missing"
      return value
    let expr (position : Nat) := do
      let .expression value ← earlier position | throw "an expression is missing"
      return value
    let next : Node ← match ← (← field 0).getStr? with
      | "anonymous" => pure <| .name .anonymous
      | "string" => pure <| .name (.str (← name 1) (← (← field 2).getStr?))
      | "number" => pure <| .name (.num (← name 1) (← (← field 2).getNat?))
      | "zero" => pure <| .level .zero
      | "succ" => pure <| .level (.succ (← level 1))
      | "max" => pure <| .level (.max (← level 1) (← level 2))
      | "imax" => pure <| .level (.imax (← level 1) (← level 2))
      | "param" => pure <| .level (.param (← name 1))
      | "bvar" => pure <| .expression (mkBVar (← (← field 1).getNat?))
      | "sort" => pure <| .expression (mkSort (← level 1))
      | "const" =>
        let levels ← (← (← field 2).getArr?).toList.mapM fun number => do
          let some (Node.level value) := done[← number.getNat?]? | throw "a universe level is missing"
          return value
        pure <| .expression (mkConst (← name 1) levels)
      | "app" => pure <| .expression (mkApp (← expr 1) (← expr 2))
      | "lam" =>
        pure <| .expression (mkLambda (← name 1) (binderInfoOfNumber (← (← field 4).getNat?)) (← expr 2) (← expr 3))
      | "forall" =>
        pure <| .expression (mkForall (← name 1) (binderInfoOfNumber (← (← field 4).getNat?)) (← expr 2) (← expr 3))
      | "let" => pure <| .expression (mkLet (← name 1) (← expr 2) (← expr 3) (← expr 4) (← (← field 5).getBool?))
      | "nat" =>
        let some number := (← (← field 1).getStr?).toNat? | throw "a number is broken"
        pure <| .expression (mkRawNatLit number)
      | "text" => pure <| .expression (.lit (.strVal (← (← field 1).getStr?)))
      | "bytes" =>
        let numbers ← (← (← field 1).getArr?).mapM (·.getNat?)
        if numbers.any (· > 255) then
          throw "a byte is broken"
        let some literal := literalOfBytes? ⟨numbers.map (·.toUInt8)⟩ | throw "this version of Lean has no literals of bytes"
        pure <| .expression (.lit literal)
      | "proj" => pure <| .expression (mkProj (← name 1) (← (← field 2).getNat?) (← expr 3))
      | tag => throw s!"there is no node '{tag}'"
    read := read.push next
  let some (.expression proof) := read.back? | throw "the text has no proof"
  return proof

end Loial
