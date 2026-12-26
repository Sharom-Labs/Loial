module

public import Lean.Syntax
import Lean.Parser.Command
import Lean.Parser.Term

/-!
# What the text above a block has to do with it

The same words in a block can mean something else after a new macro or a changed attribute further up in the file. If all of
that text counted, one more import or definition would make every recording below it useless. So this finds the commands that
matter. Lean says where the declarations are. The text between them is split into commands here, and whatever isn't known to
be harmless counts.

What isn't found here counts elsewhere: open scopes, options, and what the names in a block stand for (see `Recording.lean`).
-/

namespace Loial
open Lean

/-- A declaration of the current file. -/
public structure Declared where
  public start : String.Pos.Raw
  public stop : String.Pos.Raw
  /-- The names for which a macro can use it. -/
  words : Array String
  /-- What a macro that names it can depend on. -/
  text : String
  /-- Whether it matters for every block, because it changes how Lean elaborates or searches. -/
  counts : Bool

private def wordsOf (text : String) : Array String :=
  (text.splitToList fun c => !isIdRest c).filter (!·.isEmpty) |>.toArray

/-- Attributes of definitions that don't change what other texts mean, or that count with the uses of the definition. -/
private def harmless : List String := [
  "simp", "ext", "instance", "class", "inline", "always_inline", "noinline", "specialize", "reducible", "irreducible",
  "semireducible", "instance_reducible", "implicit_reducible", "expose", "no_expose", "fun_prop", "refl", "symm", "trans"]

private def spaced (text : String) : String :=
  " ".intercalate <| (text.splitToList Char.isWhitespace).filter (!·.isEmpty)

private def isKeyword (stx : Syntax) (word : String) : Bool :=
  stx matches .atom .. && stx.getAtomVal == word

/-- What the text of a declaration is, if it stands in the file as it is, or as a `lemma`. -/
public def declaredBy? (source : String) (stx : Syntax) : Option Declared := do
  let start ← stx.getPos?
  let stop ← stx.getTailPos?
  let text := String.Pos.Raw.extract source start stop
  let isWritten := (stx.getHeadInfo matches .original ..) && (stx.getTailInfo matches .original ..)
  guard (isWritten || (text.splitOn "lemma").length > 1 && (stx.find? (·.isOfKind ``Parser.Command.theorem)).isSome)
  let isTheorem := stx[1].isOfKind ``Parser.Command.theorem
  -- `local` and `scoped`, of an attribute or an instance.
  let isLocal := (stx.find? fun part => part.isOfKind ``Parser.Term.attrKind && !part[0].isNone).isSome
  let attributes := (stx[0].find? (·.isOfKind ``Parser.Term.attributes)).elim #[] (·[1].getSepArgs)
  let isHarmless (one : Syntax) :=
    ((wordsOf (one[1].reprint.getD "?"))[0]?).any harmless.contains
  let name := (stx.find? (·.isOfKind ``Parser.Command.declId)).bind fun id => match id[0].getId.eraseMacroScopes with
    | .str _ last => some last
    | _ => none
  let hasParts := [``Parser.Command.structure, ``Parser.Command.inductive, ``Parser.Command.classInductive].contains stx[1].getKind
  -- The proof of a theorem says nothing to those who use it.
  let last := if isTheorem then (stx[1][3].getPos?).getD stop else stop
  let text := String.Pos.Raw.extract source (stx[1].getPos?.getD start) last
  return {
    start, stop, text := spaced text
    words := if hasParts then wordsOf text else name.toArray
    counts := isLocal || !isTheorem && !attributes.all isHarmless }

/-- The text without comments. What looks like one inside a string stays. -/
private partial def withoutComments (text : String) : String :=
  go text.toList []
where
  go : List Char → List Char → String
    | '-' :: '-' :: rest, out => go (rest.dropWhile (· != '\n')) out
    | '/' :: '-' :: rest, out => go (skip rest 1) (' ' :: out)
    | '\'' :: '"' :: '\'' :: rest, out => go rest ('\'' :: '"' :: '\'' :: out)
    | '"' :: rest, out => string rest ('"' :: out)
    | c :: rest, out => go rest (c :: out)
    | [], out => String.ofList out.reverse
  string : List Char → List Char → String
    | '\\' :: c :: rest, out => string rest (c :: '\\' :: out)
    | '"' :: rest, out => go rest ('"' :: out)
    | c :: rest, out => string rest (c :: out)
    | [], out => String.ofList out.reverse
  skip : List Char → Nat → List Char
    | rest, 0 => rest
    | '/' :: '-' :: rest, depth => skip rest (depth + 1)
    | '-' :: '/' :: rest, depth => skip rest (depth - 1)
    | _ :: rest, depth => skip rest depth
    | [], _ => []

/-- Stands for a declaration in the text between the others. No text without comments has it at the start of a line. -/
private def gap : String := "--declaration"

/-- The commands in a text. Each one starts a line. An indented one stays with the one before, which then counts. -/
private def commandsIn (text : String) : Array String := Id.run do
  let mut commands := #[]
  for line in text.splitOn "\n" do
    let starts := line == gap || line.front.isAlpha || line.front == '@' || line.front == '#' || line.front == '«'
    if starts || commands.isEmpty then
      commands := commands.push line
    else
      commands := commands.modify (commands.size - 1) (· ++ "\n" ++ line)
  return commands.map spaced |>.filter (!·.isEmpty)

private def isName (word : String) : Bool :=
  !word.isEmpty && word.all fun c => isIdRest c || c == '.' || c == '«' || c == '»'

/-- Whether nothing is outside of brackets. -/
private def isBracketed (text : String) : Bool := Id.run do
  let mut depth := 0
  for c in text.toList do
    if "([{⦃".contains c then
      depth := depth + 1
    else if ")]}⦄".contains c then
      depth := depth - 1
    else if depth == 0 && !c.isWhitespace then
      return false
  return depth == 0

/-- Whether a command is one of those that count elsewhere, or not at all. Only their exact forms are. -/
private def isElsewhere (command : String) : Bool :=
  let words := command.splitOn " "
  let words := if words.length > 1 && words.getLast? == some "in" then words.dropLast else words
  let rest (words : List String) := " ".intercalate words
  match words with
  | ["module"] | ["mutual"] | ["in"] => true
  | ["namespace", name] | ["end", name] => isName name
  | ["end"] => true
  | "universe" :: names | "include" :: names => names.all isName
  | "open" :: names =>
    names.all fun word => word == "→" || isName ((word.toList.filter fun c => !"(),".contains c) |> String.ofList)
  | "variable" :: binders | "omit" :: binders => isBracketed (rest binders)
  | ["set_option", name, value] => isName name && (isName value || value.startsWith "\"" && value.endsWith "\"")
  | words => match words.dropWhile ["public", "meta", "noncomputable", "@[expose]"].contains with
    | ["section"] => true
    | ["section", name] | ["import", name] | ["import", "all", name] => isName name
    | _ => false

/-- The string literals before the first `=>`: the symbols of a macro or notation. -/
private def symbolsOf (command : String) : Array String :=
  let parts := ((command.splitOn "=>").headD "").splitOn "\""
  (parts.toArray.mapIdx fun number part => (number, part.trimAscii.toString)).filterMap fun (number, part) =>
    if number % 2 == 1 && !part.isEmpty then some part else none

/-- One command above that can matter. -/
private inductive Command where
  /-- For every block. -/
  | always (text : String)
  /-- For blocks with one of its symbols. -/
  | withSymbols (text : String) (symbols : Array String)
  /-- If a macro that matters names it. -/
  | named (text : String) (words : Array String)
  deriving Inhabited

private def Command.text : Command → String
  | .always text | .withSymbols text _ | .named text _ => text

public structure Above where
  private commands : Array Command := #[]
  deriving Inhabited

/-- The word behind modifiers and attributes. -/
private def keywordOf (command : String) : String :=
  let words := (command.splitOn " ").dropWhile fun word => ["local", "scoped", "public", "meta"].contains word || word.startsWith "@["
  ((words.headD "").splitOn ":").headD ""

/--
The symbols of this file for which a command has rules, or none if one of its rules is for other syntax. A rule begins with
`|` and a quoted pattern. Its first word that isn't a variable says what it is for. A `match` in the result looks the same, and
then the command can count although it needn't.
-/
private def ruledSymbols (command : String) (symbols : Array String) : Array String := Id.run do
  let mut found := #[]
  for rule in (command.splitOn "| `(").drop 1 do
    let pattern := (rule.splitOn "=>").headD ""
    let pattern := match pattern.splitOn "| " with
      | category :: rest@(_ :: _) => if isName category then "| ".intercalate rest else pattern
      | _ => pattern
    let some first := (pattern.splitOn " ").find? fun word => !word.isEmpty && !word.startsWith "$" | return #[]
    let first := (first.splitOn "$").headD ""
    let isFor (symbol : String) :=
      if symbol.all isIdRest then (first.takeWhile isIdRest).toString == symbol else first.startsWith symbol
    let some symbol := symbols.find? isFor | return #[]
    found := found.push symbol
  return found

public def Above.new (source : String) (declared : Array Declared) (before : String.Pos.Raw) : Above := Id.run do
  let mut texts := #[]
  let mut last : String.Pos.Raw := 0
  let mut inside := #[]
  for one in (declared.filter (·.stop ≤ before)).qsort (·.start < ·.start) do
    if last ≤ one.start then
      texts := texts.push (String.Pos.Raw.extract source last one.start)
      inside := inside.push one
      last := one.stop
  let mut commands : Array Command := #[]
  let mut symbols := #[]
  let mut number := 0
  let text := s!"\n{gap}\n".intercalate <| (texts.push (String.Pos.Raw.extract source last before)).toList.map withoutComments
  let all := commandsIn text
  for command in all, position in 0...* do
    if command == gap then
      let some one := inside[number]? | continue
      number := number + 1
      commands := commands.push (if one.counts then .always one.text else .named one.text one.words)
    else if isElsewhere command then
      -- `open A in` counts with the command that it is for.
      if command.endsWith " in" && all[position + 1]?.any fun next => next != gap && !isElsewhere next then
        commands := commands.push (.always command)
    else
      let keyword := keywordOf command
      if ["macro", "syntax", "elab", "notation", "notation3", "infix", "infixl", "infixr", "prefix", "postfix"].contains keyword then
        let own := symbolsOf command
        symbols := symbols ++ own
        commands := commands.push (if own.isEmpty then .always command else .withSymbols command own)
      else if ["macro_rules", "elab_rules"].contains keyword then
        let own := ruledSymbols command symbols
        commands := commands.push (if own.isEmpty then .always command else .withSymbols command own)
      else
        commands := commands.push (.always command)
  return { commands }

/-- What matters for a block with these symbols, in the order of the file. -/
public partial def Above.mattersFor (above : Above) (symbols : Std.HashSet String) : Array String := Id.run do
  let mut chosen := above.commands.map (· matches .always _)
  let isCode (command : Command) := !(command.text.startsWith "attribute")
  let mut texts := above.commands.filter fun command => command matches .always _ && isCode command
  let mut words : Std.HashSet String := texts.foldl (init := {}) fun words one => words.insertMany (wordsOf one.text)
  let mut hasMore := true
  while hasMore do
    hasMore := false
    for command in above.commands, number in 0...* do
      if chosen[number]! then
        continue
      let matters := match command with
        | .always _ => true
        | .withSymbols _ own => own.any fun symbol =>
          symbols.contains symbol || texts.any fun other => (other.text.splitOn symbol).length > 1
        | .named _ own => own.any words.contains
      if matters then
        chosen := chosen.set! number true
        texts := texts.push command
        words := words.insertMany (wordsOf command.text)
        hasMore := true
  return (above.commands.zip chosen).filterMap fun (command, isChosen) => if isChosen then some command.text else none

end Loial
