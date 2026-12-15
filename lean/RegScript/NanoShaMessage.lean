import Std.Tactic.BVDecide
import RegScript.NanoShaDigest
import RegScript.Sha256Frame

namespace RegScript.NanoBase.ShaMessage
open Std.Tactic.BVDecide

private abbrev ByteExpr := BVExpr 8
private def literal (c : UInt8) : ByteExpr := .const c.toBitVec
private def join (a b c d : ByteExpr) : ShaBlock.Word :=
  .append a (.append b (.append c d rfl) rfl) rfl

private def symbolic (n : Nat) := List.ofFn fun i : Fin n => (BVExpr.var i.val : ByteExpr)
private def assignment (input : Vector UInt8 n) : BVExpr.Assignment :=
  Lean.RArray.ofFn (fun i : Fin (n+1) =>
    BVExpr.PackedBitVec.mk ((input.toArray[i.val]?).getD 0).toBitVec) (by omega)

private def byte (a : BVExpr.Assignment) (x : ByteExpr) : UInt8 := ⟨x.eval a⟩

private theorem bytes_eq (input : Vector UInt8 n) :
    (symbolic n).map (byte (assignment input)) = input.toList := by
  apply List.ext_getElem
  · simp [symbolic]
  · intro i h₁ h₂
    have hi : i < n := by simpa using h₂
    simp only [symbolic, List.getElem_map, List.getElem_ofFn, byte, BVExpr.eval_var,
      assignment, BVExpr.Assignment.get]
    rw [Lean.RArray.get_ofFn _ _ (⟨i,by omega⟩ : Fin (n+1))]
    simp [hi]

private theorem join_eq (a : BVExpr.Assignment) (p q r t : ByteExpr) :
    ShaBlock.value a (join p q r t) = Sha256Frame.bigWord (byte a p) (byte a q) (byte a r) (byte a t) := by
  apply UInt32.toBitVec_inj.mp
  simp only [ShaBlock.value, join, BVExpr.eval_append, byte, Sha256Frame.bigWord,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
  bv_decide

private def step (st : Sha256Core.State ShaBlock.Word) (w : Vector ShaBlock.Word 16) :=
  Sha256Core.block ShaBlock.ops st w.toArray

private def expression (n : Nat) : BVExpr 256 :=
  ShaBlock.join (Sha256Frame.process literal join step (Sha256Frame.initial.map ShaBlock.ops.literal) (symbolic n))

private def state (input : Vector UInt8 n) :=
  Sha256Frame.process id Sha256Frame.bigWord
    (fun st w => Sha256Core.block (Hash.blockWords Hash.nativeWords) st w.toArray) Sha256Frame.initial input.toList

private theorem expression_eq (input : Vector UInt8 n) :
    (expression n).eval (assignment input) = ShaBlock.encoding (state input) := by
  rw [expression, ShaBlock.join_eq]
  congr 1
  let a := assignment input
  have h := Sha256Frame.process_map (byte a) (ShaBlock.value a) (Sha256Core.State.map (ShaBlock.value a))
    literal id join Sha256Frame.bigWord step
    (fun st w => Sha256Core.block (Hash.blockWords Hash.nativeWords) st w.toArray)
    (Sha256Frame.initial.map ShaBlock.ops.literal) (symbolic n)
    (fun _ => rfl) (join_eq a) (fun s ws => (ShaBlock.preserves a).block_eq s ws.toArray)
  rw [h, bytes_eq]
  rfl

/-- A single closed body per public message length. Only its input pins
vary between messages. Padding, state, and every block and round are
compiled into its gates. -/
def circuit (length : Nat) := Circuit.wordProgram (expression length)

def inputFrame (input : Vector UInt8 n) := (circuit n).input (assignment input)

def decode (bits : BitVec 256) := Sha256Frame.digestBytes (ShaBlock.unpack bits)

/-- The 32 output bytes of one physical run equal the release SHA-256
on all raw messages of the specified length, including the empty input. -/
theorem circuit_eq (input : Vector UInt8 n) :
    (run (circuit n).body (inputFrame input)).map (fun f => decode ((circuit n).read f)) =
      some (Hash.sha256 input.toList) := by
  have h := Circuit.wordProgram_eq (expression n) (assignment input)
  change (run (circuit n).body (inputFrame input)).map (circuit n).read = _ at h
  rw [expression_eq] at h
  rw [← Function.comp_def (f := decode), ← Option.map_map, h]
  simp only [Option.map_some, decode, ShaBlock.unpack_encoding]
  exact congrArg some (Hash.sha256WithBlock_as_plan _ _).symm

def compute (input : Vector UInt8 n) := decode ((circuit n).compute (assignment input))

theorem compute_eq (input : Vector UInt8 n) : compute input = Hash.sha256 input.toList := by
  unfold compute circuit
  rw [Circuit.compute_eq, expression_eq, decode, ShaBlock.unpack_encoding]
  exact (Hash.sha256WithBlock_as_plan _ _).symm

end RegScript.NanoBase.ShaMessage
