module
public meta import Lean
open Lean in
run_cmd Elab.Command.liftCoreM <| addDecl (.thmDecl { name := `x, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
