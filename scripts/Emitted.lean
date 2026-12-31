import SnappyAsm.X64.Exports
import Kraken.X64.PrintATT

/-! # The released assembly is the proved program

The emitter runs compiled Lean, and compiled code can be exchanged without changing what a
definition means (`implemented_by`, `extern`, `csimp`). So the emitter is not trusted here. This
file reads each committed `.s` back and has the kernel compute that every line is the printed
form of the directive the theorems are about. The kernel knows nothing of compiled code. -/

set_option Elab.async false

open Lean Elab Command
open SnappyAsm.X64.Exports

namespace SnappyAsm.Emitted

/-- A long list in rows of 64, so that no term is thousands of elements deep. -/
def rows : Nat → List Nat → List (List Nat)
  | 0, rest => [rest]
  | count + 1, rest => rest.take 64 :: rows count (rest.drop 64)

/-- A directive as its line of assembly; a table as the numbers in it. -/
def printed : Kraken.X64.Directive → String ⊕ List (List Nat)
  | .byteArray bytes => .inr (rows (bytes.size / 64) (bytes.data.toList.map UInt8.toNat))
  | directive => .inl (Kraken.X64.ATT.directive directive)

/-- ELF metadata, which holds no instruction. -/
def metadata (symbol line : String) : Bool :=
  line == ".text" || line == ".p2align 6" || line == ".section .note.GNU-stack,\"\",@progbits" ||
  line == s!".globl {symbol}" || line == s!".type {symbol}, @function" ||
  [".globl nyx_snappy_", ".hidden nyx_snappy_", ".type nyx_snappy_", ".size nyx_snappy_"].any
    (line.startsWith ·)

def table : Expr := toTypeExpr (List (List Nat))

/-- A line as the literal that `printed` has to equal, or an error when it is not canonical. -/
def literal (line : String) : CommandElabM Expr := do
  if line.startsWith ".byte " then
    let numbers := ((line.drop 6).toString.splitOn ", ").map String.toNat!
    unless line == ".byte " ++ ", ".intercalate (numbers.map toString) do
      throwError "Unexpected table line"
    return mkApp3 (mkConst ``Sum.inr [0, 0]) (mkConst ``String) table
      (toExpr (rows (numbers.length / 64) numbers))
  return mkApp3 (mkConst ``Sum.inl [0, 0]) (mkConst ``String) table (toExpr line)

def check (name : Name) (statement : Expr) : CommandElabM Unit := do
  let some (_, _, right) := statement.eq? | throwError "not an equation"
  let proof ← liftTermElabM <| Meta.mkEqRefl right
  -- `addDecl` checks `rfl : left = right` in the kernel, by computing both sides.
  liftCoreM <| addDecl <| .thmDecl {name, levelParams := [], type := statement, value := proof}

run_cmd do
  -- The controls check other files, and may name the one entry they changed.
  let directory := (← IO.getEnv "SNAPPY_GENERATED").getD "asm/x86-64/generated"
  let only ← IO.getEnv "SNAPPY_EMITTED_ONLY"
  let files := (← System.FilePath.readDir directory).filter (·.path.extension == some "s")
  let line := mkApp2 (mkConst ``Sum [0, 0]) (mkConst ``String) table
  let mut names : Array (String × String) := #[]
  for (name, _, _) in entries do
    let index := names.size
    let lines := (← IO.FS.readFile s!"{directory}/{name}.s").splitOn "\n"
    let some globl := lines[1]? | throwError "{name}.s is empty"
    let symbol := (globl.drop 7).toString
    names := names.push (name, symbol)
    if only.any (· != name) then continue
    let (head, rest) := lines.span (· != ".p2align 6")
    let (body, tail) := (rest.drop 1).span (!·.startsWith ".size ")
    unless (head ++ tail.dropLast).all (metadata symbol) && tail.getLast? == some "" do
      throwError "{name}.s has something other than metadata around its program"
    let program ← liftTermElabM do
      let term ← Term.elabTerm (← `((entries.map (·.2.2))[$(quote index)]!)) none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars term
    let literals ← body.mapM literal
    let right ← liftTermElabM <| Meta.mkListLit line literals
    let left := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Kraken.X64.Directive) line
      (mkConst ``printed) program
    check (.mkSimple s!"emitted {name}") (mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``List [0]) line) left right)
    logInfo m!"{name}.s is its proved program: {body.length} lines"
  -- The names, too, are those of the proved registry.
  let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``String)
  let left ← liftTermElabM do
    let term ← Term.elabTerm (← `(entries.map fun entry => (entry.1, entry.2.1))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars term
  check `emitted_names (mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``List [0]) pair) left (toExpr names.toList))
  unless files.size == names.size do throwError "A released file has no proved program"

end SnappyAsm.Emitted
