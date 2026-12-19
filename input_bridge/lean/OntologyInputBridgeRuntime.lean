import Lean
import OntologyInputBridge

/-! Diagnostic adapter. JSON decoding and filesystem transport are not
formally verified. Crucially, the independent Lean checker consumes the
original file separately from its proposed certificate. -/
namespace OntologyAssurance.OWL.InputBridge.Runtime
open Lean

def decodeIndex (n : Nat) (j : Json) : Except String (Fin n) := do
  let k ← j.getNat?
  if h : k < n then pure ⟨k,h⟩ else throw "class index out of bounds"

def decodeExpr (n : Nat) : Nat → Json → Except String (SurfaceExpr n)
  | 0, _ => .error "expression depth limit"
  | fuel+1,j => do
    let a ← j.getArr?
    match a.toList with
    | [op, x] =>
      match ← op.getStr? with
      | "atom" => return .atom (← decodeIndex n x)
      | "neg" => return .neg (← decodeExpr n fuel x)
      | _ => throw "bad unary expression"
    | [op,x,y] =>
      let l ← decodeExpr n fuel x
      let r ← decodeExpr n fuel y
      match ← op.getStr? with
      | "and2" => return .and2 l r
      | "andMore" => return .andMore l r
      | "or2" => return .or2 l r
      | "orMore" => return .orMore l r
      | _ => throw "bad binary expression"
    | _ => throw "invalid expression arity"

def decodeStatement (n : Nat) (j : Json) : Except String (Statement n) := do
  let a ← j.getArr?
  match a.toList with
  | [op] => if (← op.getStr?) == "windowDecl" then return .windowDecl else throw "bad declaration"
  | [op,x] => if (← op.getStr?) == "classDecl" then return .classDecl (← decodeIndex n x) else throw "bad declaration"
  | [op,x,y] =>
    let l ← decodeExpr n 129 x
    let r ← decodeExpr n 129 y
    match ← op.getStr? with
    | "sub" => return .sub l r
    | "equiv" => return .equiv l r
    | _ => throw "bad axiom"
  | _ => throw "invalid statement arity"

/-- A heterogeneous typed certificate: class count comes from the name table. -/
structure Witness where
  names : List String
  statements : List (Statement names.length)
  gaps : List String

def decodeWitness (j : Json) : Except String Witness := do
  let names ← ((← (← j.getObjVal? "names").getArr?).toList.mapM Json.getStr?)
  let statements ← ((← (← j.getObjVal? "statements").getArr?).toList.mapM (decodeStatement names.length))
  let gaps ← ((← (← j.getObjVal? "gaps").getArr?).toList.mapM Json.getStr?)
  return ⟨names,statements,gaps⟩

def truthCode {n : Nat} (T : List (Axiom n)) (row : Nat) : Nat :=
  (T.map (fun ax => ax.eval (fun i => row.testBit i.val))).foldr
    (fun b acc => (if b then 1 else 0) + 2 * acc) 0

def runCase (root : System.FilePath) (j : Json) : IO (Bool × Nat) := do
  let id ← IO.ofExcept (j.getObjVal? "id" >>= Json.getStr?)
  unless validName id do throw (IO.userError "unsafe fixture id")
  let source ← IO.FS.readFile (root / (id ++ ".ofn"))
  let accept ← IO.ofExcept (j.getObjVal? "accept" >>= Json.getBool?)
  let cert ← IO.ofExcept (j.getObjVal? "certificate")
  match decodeWitness cert with
  | .error e =>
    if accept then throw (IO.userError (id ++ ": " ++ e)) else pure (false,0)
  | .ok w =>
    match checkedTBox source w.names w.statements w.gaps with
    | none =>
      if accept then throw (IO.userError (id ++ ": rejected valid certificate")) else pure (false,0)
    | some T =>
      unless accept do throw (IO.userError (id ++ ": accepted invalid certificate"))
      let expected ← IO.ofExcept ((j.getObjVal? "truth" >>= Json.getArr?).bind (fun a => a.toList.mapM Json.getNat?))
      if w.names.length > 10 then throw (IO.userError "diagnostic assignment limit")
      let actual := (List.range (2^w.names.length)).map (truthCode T)
      unless actual == expected do throw (IO.userError (id ++ ": truth vector mismatch"))
      pure (true,actual.length)

def execute (root : System.FilePath) : IO Unit := do
  let input ← IO.FS.readFile (root / "cases.json")
  let cases ← IO.ofExcept (Json.parse input >>= Json.getArr?)
  let mut accepted := 0
  let mut rejected := 0
  let mut rows := 0
  for j in cases do
    let (ok,num) ← runCase root j
    if ok then accepted := accepted+1 else rejected := rejected+1
    rows := rows+num
  unless accepted == 260 && rows == 4331 && rejected == 44 do
    throw (IO.userError s!"unexpected coverage: {accepted} {rejected} {rows}")
  IO.println s!"LEAN_RUNTIME_PASS accepted={accepted} rejected={rejected} assignment_truth_vectors={rows}"

end OntologyAssurance.OWL.InputBridge.Runtime

def main (args : List String) : IO Unit := do
  match args with
  | [root] => OntologyAssurance.OWL.InputBridge.Runtime.execute ⟨root⟩
  | _ => throw (IO.userError "usage: lean --run OntologyInputBridgeRuntime.lean FIXTURE_DIR")
