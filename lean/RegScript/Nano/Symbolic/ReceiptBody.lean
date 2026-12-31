import RegScript.Nano.Symbolic.LastLeaf
import RegScript.Nano.Symbolic.Value
import RegScript.Nano.Admission.CandidateProbe

namespace RegScript.NanoBase.Symbolic.ReceiptBody
open Std.Tactic.BVDecide

/-- The byte stream and receipt have fixed locations for a given stream length.
Only the scratch beyond them depends on the expression. -/
def width (n : Nat) (e : BVExpr 161) := 8*n + 161 + (Circuit.wordProgram e).size

def stream (n : Nat) (e : BVExpr 161) : Layout (8*n) (width n e) :=
  Layout.slice 0 (by unfold width; omega)

def output (n : Nat) (e : BVExpr 161) : Layout 161 (width n e) :=
  Layout.slice (8*n) (by unfold width; omega)

private def scratch (n : Nat) (e : BVExpr 161) :
    Layout (Circuit.wordProgram e).size (width n e) :=
  Layout.slice (8*n + 161) (Nat.le_refl _)

def streamBits (w : Vector UInt8 n) : Frame (8*n) :=
  fun i => (w.toArray[i.val / 8]?.getD 0).toBitVec.getLsbD (i.val % 8)

def input (e : BVExpr 161) (w : Vector UInt8 n) : Frame (width n e) :=
  (stream n e).put (fun _ => false) (streamBits w)

private def wire (n : Nat) (b : BVBit) : Source (8*n) :=
  if h : b.var < n ∧ b.idx.val < 8 then .pin ⟨8*b.var + b.idx.val, by omega⟩
  else .literal false

def body (n : Nat) (e : BVExpr 161) : Body (width n e) :=
  (Circuit.wordProgram e).call (stream n e) (scratch n e) (output n e) (wire n)

/-- ShaMessage.assignment ends in a zero byte. Out-of-range variables
and excess bits of in-range variables therefore use constant false. -/
private theorem wire_eq (w : Vector UInt8 n) (b : BVBit) :
    (wire n b).read (streamBits w) = (ShaMessage.assignment w).toAIGAssignment b := by
  rw [BVExpr.Assignment.toAIGAssignment_apply, BVExpr.Assignment.get, ShaMessage.assignment]
  by_cases byte : b.var < n
  · rw [Lean.RArray.get_ofFn _ _ (⟨b.var, by omega⟩ : Fin (n+1))]
    by_cases bit : b.idx.val < 8
    · simp [wire, byte, bit, Source.read, streamBits,
        show (8*b.var+b.idx.val)/8 = b.var by omega, show (8*b.var+b.idx.val)%8 = b.idx.val by omega]
    · simp [wire, bit, Source.read, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt bit)]
  · rw [get_last _ _ (Nat.le_of_not_gt byte)]
    simp [wire, byte, Source.read]

theorem run_eq (e : BVExpr 161) (w : Vector UInt8 n) (f : Frame (width n e))
    (encoded : (stream n e).get f = streamBits w) :
    ∃ g, run (body n e) f = some g ∧
      CandidateProbe.bits ((output n e).get g) = e.eval (ShaMessage.assignment w) := by
  have apart (i : Fin (8*n)) : (scratch n e).localPin ((stream n e).pin i) = none := by
    simp [scratch, stream, Layout.slice]; omega
  have off (i : Fin (Circuit.wordProgram e).size) :
      (output n e).localPin ((scratch n e).pin i) = none := by
    simp [output, scratch, Layout.slice]
  obtain ⟨g, done, written, _⟩ := Circuit.call_eq e (stream n e) (scratch n e) (output n e)
    (wire n) f (ShaMessage.assignment w) apart off (by rw [encoded]; exact wire_eq w)
  refine ⟨g, done, ?_⟩
  exact BitVec.eq_of_getLsbD_eq fun i hi =>
    (CandidateProbe.bits_at _ ⟨i,hi⟩).trans (written ⟨i,hi⟩)

theorem body_eq (e : BVExpr 161) (w : Vector UInt8 n) :
    ∃ f, run (body n e) (input e w) = some f ∧
      CandidateProbe.bits ((output n e).get f) = e.eval (ShaMessage.assignment w) :=
  run_eq e w _ (Layout.get_put ..)

/-- The literal scalar entry has an exact-size input and a fixed output
location. Any unreachable failure publishes an all-zero receipt. -/
def execute (e : BVExpr 161) (w : Vector UInt8 n) : BitVec 161 :=
  ((run (body n e) (input e w)).map fun f => CandidateProbe.bits ((output n e).get f)).getD 0

theorem execute_eq (e : BVExpr 161) (w : Vector UInt8 n) :
    execute e w = e.eval (ShaMessage.assignment w) := by
  obtain ⟨f, ran, out⟩ := body_eq e w
  simp only [execute, ran, Option.map_some, Option.getD_some, out]

private def vectorRun (e : BVExpr 161) (w : Vector UInt8 n) :=
  (Circuit.wordProgram e).compute (ShaMessage.assignment w)

-- The numbered gates see the same input assignment without the
-- surrounding copy to and from the fixed receipt layout.
@[csimp] private theorem execute_vector : @execute = @vectorRun := by
  funext n e w
  exact (execute_eq e w).trans (Circuit.compute_eq e (ShaMessage.assignment w)).symm

end RegScript.NanoBase.Symbolic.ReceiptBody
