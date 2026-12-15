import RegScript.NanoSerialize
import RegScript.NanoAddress
import RegScript.NanoBytes
import RegScript.NanoWord
import RegScript.Transaction

namespace RegScript.NanoBase.Auth

/-- Bit 8 of b + (255-a) is set exactly when a is below b. Both
operands occupy eight lanes of the packed NanoBase adder. -/
def byteLt (a b : UInt8) : Bool :=
  (add32 b.toUInt32 (xor32 a.toUInt32 255)).toBitVec.getLsbD 8

theorem byteLt_eq (a b : UInt8) : byteLt a b = decide (a < b) := by
  rw [byteLt, add32_eq, xor32_eq]
  bv_decide

def bytesLt : Bytes → Bytes → Bool
  | [], [] | _::_, [] => false
  | [], _::_ => true
  | a::as, b::bs => if byteEq a b then bytesLt as bs else byteLt a b

theorem bytesLt_eq (as bs : Bytes) : bytesLt as bs = decide (as < bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [bytesLt]
  | cons a as ih =>
    cases bs with
    | nil => simp [bytesLt]
    | cons b bs =>
      by_cases h : a = b
      · subst b; simp [bytesLt, byteEq_eq, ih]
      · simp [bytesLt, byteEq_eq, byteLt_eq, h, List.cons_lt_cons_iff,
          beq_eq_false_iff_ne.mpr h]

def merkleRoot (sha : Bytes → Bytes) (siblings leaf : Bytes) : Bytes :=
  ((List.range (siblings.length / 32)).foldl (fun (root, rest) _ =>
    let sibling := rest.take 32
    let pair := if bytesLt root sibling then root ++ sibling else sibling ++ root
    (Host.tagged sha "TapBranch" pair, rest.drop 32)) (leaf, siblings)).1

theorem merkleRoot_eq : merkleRoot = Host.merkleRoot := by
  funext sha path leaf
  simp only [merkleRoot, Host.merkleRoot, bytesLt_eq, decide_eq_true_eq]

structure SigMode where
  anyone : Bool
  allOutputs : Bool
  single : Bool
deriving DecidableEq

private def mode (n : Nat) : Option SigMode :=
  if [0, 1, 2, 3, 129, 130, 131].contains n then
    some ⟨decide (128 ≤ n), decide (n % 4 ≤ 1), decide (n % 4 = 3)⟩
  else none

private def emitMode (n : Nat) : Body 11 :=
  match mode n with
  | none => .reject
  | some m => .seq (.literal 8 m.anyone) (.seq (.literal 9 m.allOutputs) (.literal 10 m.single))

private def flagBit (i : Fin 8) : Fin 11 := ⟨i.val, by omega⟩

def sigFlags : Body 11 := select (byteBits flagBit) 0 emitMode

def sigMode (t : UInt8) : Option SigMode :=
  (run sigFlags (fun i => t.toBitVec.getLsbD i.val)).map fun s => ⟨s 8, s 9, s 10⟩

theorem sigMode_eq (t : UInt8) : sigMode t = mode t.toNat := by
  unfold sigMode sigFlags
  rw [select_byte flagBit _ t (fun _ => rfl)]
  cases h : mode t.toNat with
  | none => simp [emitMode, h, run]
  | some m => cases m; simp [emitMode, h, run]

/-- SIGHASH dispatch uses a NanoBase program over the hash type byte. -/
def sighash (sha : Bytes → Bytes) (tx : Host.Tx) (index : UInt32)
    (leaf : Bytes) (annex : Option Bytes) (site : Nat) (t : UInt8) : Option Bytes := do
  let m ← sigMode t
  guard (natLt site 4294967296)
  let input ← tx.inputs[index.toNat]?
  let common := if m.anyone then [] else
    sha (tx.inputs.flatMap prevout) ++
    sha (tx.inputs.flatMap (fun i => le 8 i.spent.amount.toNat)) ++
    sha (tx.inputs.flatMap (fun i => varBytes i.spent.script)) ++
    sha (tx.inputs.flatMap (fun i => le 4 i.sequence.toNat))
  let allOut := if m.allOutputs then sha (tx.outputs.flatMap output) else []
  let current := if m.anyone then prevout input ++ output input.spent ++ le 4 input.sequence.toNat
    else le 4 index.toNat
  let ann := (annex.map (fun a => sha (varBytes a))).getD []
  let single ← if m.single then (tx.outputs[index.toNat]?).map (fun o => sha (output o)) else some []
  let msg := [t] ++ le 4 tx.version.toNat ++ le 4 tx.lockTime.toNat ++ common ++ allOut ++
    [if annex.isSome then 3 else 2] ++ current ++ ann ++ single
  return Host.tagged sha "TapSighash" ([0] ++ msg ++ leaf ++ [0] ++ le 4 site)

private theorem validFlag (t : UInt8) :
    [0,1,2,3,129,130,131].contains t.toNat = [0,1,2,3,129,130,131].contains t := by
  have full : ∀ i : Fin 256, [0,1,2,3,129,130,131].contains i.val =
      [0,1,2,3,129,130,131].contains i.val.toUInt8 := by decide +kernel
  simpa using full t.toFin

theorem sighash_eq : sighash = Host.sighash := by
  funext sha tx index leaf annex site t
  have anyEq : (128 ≤ t.toNat) = (t ≥ 0x80) := by rfl
  simp only [sighash, Host.sighash, sigMode_eq, mode, validFlag, anyEq, le_eq, varBytes_eq, prevout_eq, output_eq, natLt_eq,
    show (site < 4294967296) = (site ≤ 4294967295) by apply propext; omega]
  cases [0,1,2,3,129,130,131].contains t <;> simp [guard, failure]

end RegScript.NanoBase.Auth
