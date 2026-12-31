import RegScript.Verifier.Programs.Walk
import RegScript.Verifier.Printer
import RegScript.Hash

/-! Both grammars share the generated walk. Insert the extra dispatch
arms after reading the discriminator and before the base SUCCESS test. -/
namespace RegScript.RestrictedC.Verifier.Extended

structure Arm where
  offset : Nat
  branch : Stmt

private def m := Expr.load (.param "m" "Machine *")
private def scan := Expr.load (.param "scan" b)
private def dst := Expr.load (.param "dst" u)

private def dispatch (test reader kind dest : Expr) : Stmt :=
  let args := "(Machine *, Reader *, uint8_t, unsigned int, _Bool)"
  let fn := Expr.convert .function ("Outcome (*)" ++ args) (.fn "rs_extension" ("Outcome " ++ args))
  .branch test (.ret (.call "Outcome" fn [m, reader, kind, dest, scan])) .absent

def primary : Arm :=
  let h := Expr.load (.param "header" w8)
  let eq := fun n => Expr.op "==" i (.convert .integral i h) (.hex n)
  let family := fun name => Expr.op "==" i (.load (.var "op" u))
    (.convert .integral u (.enumVal name))
  let test := Expr.op "||" i (.op "||" i (.op "||" i (eq 0x5f) (eq 0xcf))
    (family "OP_HASH")) (family "OP_JOIN")
  ⟨2, dispatch test
    (.load (.var "r" "Reader *")) h (.load (.var "dst" u))⟩

def policy : Arm :=
  let k := Expr.load (.var "kind" w8)
  let cmp := fun op n => Expr.op op i (.convert .integral i k) (.hex n)
  ⟨2, dispatch (.op "||" i (cmp "==" 0x30) (cmp "==" 0x32))
    (.load (.param "r" "Reader *")) k dst⟩

def constant : Arm :=
  let id := Expr.load (.var "id" w64)
  let cmp := fun op n => Expr.op op i id (.convert .integral w64 (.num n))
  let args := "(Machine *, unsigned int, uint64_t, _Bool)"
  let fn := Expr.convert .function ("Outcome (*)" ++ args)
    (.fn "rs_initial_state" ("Outcome " ++ args))
  ⟨5, .branch (.op "&&" i (cmp ">=" 16) (cmp "<=" 22))
    (.ret (.call "Outcome" fn [m, dst, id, scan])) .absent⟩

def Arm.apply (a : Arm) (p : Program) : Program :=
  match p.body with
  | .block xs => {p with body := .block (xs.insertIdx a.offset a.branch)}
  | _ => p

def region (p : Program) : String × String := Id.run do
  let arm? := match p.name with
    | "packed_instruction" => some primary
    | "packed_policy" => some policy
    | "packed_constant" => some constant
    | _ => none
  let some arm := arm? | return (p.name, p.render)
  let .block xs := p.body | return (p.name, p.render)
  let before := ({p with body := .block (xs.take arm.offset)}.render.splitOn "\n").length - 1
  let lines := p.render.splitOn "\n"
  let body := lines.take before ++ ["#ifdef RS_EXTENSIONS", "    " ++ arm.branch.render 4,
    "#endif"] ++ lines.drop before
  return (p.name, String.intercalate "\n" body)

/-- Compute each tag prefix once while generating C. -/
def initialStates : List Bytes :=
  let tags := ["TapLeaf", "TapBranch", "TapSighash", "TapTweak", "BIP0340/challenge",
    "RegisterScript/BIP340SCHNORR/expand"]
  let initial := Sha256Frame.initial
  (Sha256Frame.digestBytes initial ++ List.replicate 8 0) :: tags.map fun tag =>
    let h := Hash.sha256 tag.toUTF8.data.toList
    let ws := Sha256Frame.blockWords 0 Sha256Frame.bigWord (h ++ h).toArray 0
    let next := Sha256Core.block (Hash.blockWords Hash.nativeWords) initial ws.toArray
    Sha256Frame.digestBytes next ++ [64,0,0,0,0,0,0,0]

def table : String :=
  let row := fun (v : Bytes) =>
    "    {" ++ String.intercalate ", " (v.map fun x => (Expr.hex x.toNat).render) ++ "}"
  "static const uint8_t initial_states[7][40] = {\n" ++
    String.intercalate ",\n" (initialStates.map row) ++ "\n};"

end RegScript.RestrictedC.Verifier.Extended
