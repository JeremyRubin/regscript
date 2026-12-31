import RegScript.Nano.Receipt.Receipt
import RegScript.Nano.Meter.ExecMeter
import RegScript.Nano.Program.PortProgram
import RegScript.Nano.Admission.HeaderFacts
import RegScript.CSourceReleasePublic

namespace RegScript.NanoBase.FinalReceipt
open Std.Tactic.BVDecide CandidateProbe PooledEntry

/-- The funded admission word and the four live execution counters use
their existing physical layouts. The extra bit represents a final fuel
value beyond the uint32 range of the public machine. -/
structure Ports (n : Nat) where
  entry : Fin 65 → Fin n
  counters : Fin 128 → Fin n
  overflow : Fin n

private def ports (p : Ports n) : Lean.RArray (PortProgram.Port n) :=
  .branch 2 (.branch 1 (.leaf ⟨65,p.entry⟩) (.leaf ⟨128,p.counters⟩)) (.leaf ⟨1,fun _ => p.overflow⟩)

private def spentInput (e : BVExpr 65) (c : BVExpr 128) (over : BVExpr 1) : BVExpr 128 :=
  .append (.extract 0 32 over) (.append (.extract 0 32 c)
    (.append (.extract 0 32 e) (.extract 32 32 e) rfl) rfl) rfl

private def expression : BVExpr 161 :=
  let e : BVExpr 65 := .var 0
  let c : BVExpr 128 := .var 1
  let over : BVExpr 1 := .var 2
  HeaderFacts.select (.extract 64 1 e)
    (.append (.const 1#1) (.append (ReceiptProgram.calculate (spentInput e c over)) c rfl) rfl)
    (.const 0)

def count := (Circuit.wordProgram expression).size

/-- The low 128 output pins are the remaining fuel, dispatches, hash
calls and blocks. Spent follows those words, then the acceptance bit. -/
def body (p : Ports n) (src : Layout n frame) (scratch : Layout count frame)
    (out : Layout 161 frame) : Body frame :=
  (Circuit.wordProgram expression).call src scratch out (PortProgram.wire (ports p))

def decode (v : BitVec 161) : Observation :=
  let c := ExecMeter.unpack (v.extractLsb' 0 128)
  ⟨v.getLsbD 160,c.remaining,⟨⟨v.extractLsb' 128 32⟩,c.remaining,c.dispatched,c.calls,c.blocks⟩⟩

private theorem decode_valid (z : BitVec 32) (v : BitVec 128) :
    decode (1#1 ++ (z ++ v)) = let c := ExecMeter.unpack v
      ⟨true,c.remaining,⟨⟨z⟩,c.remaining,c.dispatched,c.calls,c.blocks⟩⟩ := by
  have hi : (1#1 ++ (z ++ v)).getLsbD 160 = true := by rw [BitVec.getLsbD_append]; rfl
  have lo : (1#1 ++ (z ++ v)).extractLsb' 0 128 = v := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_right]
  have sp : (1#1 ++ (z ++ v)).extractLsb' 128 32 = z := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_left]
  simp only [decode,hi,lo,sp]

def observation (e : BitVec 65) (v : BitVec 128) (over : Bool) : Observation :=
  let c := ExecMeter.unpack v
  let z : UInt32 := ⟨e.extractLsb' 32 32⟩
  let b : UInt32 := ⟨e.extractLsb' 0 32⟩
  if e.getLsbD 64 then
    let spent := if over || b<c.remaining then z else z+(b-c.remaining)
    ⟨true,c.remaining,⟨spent,c.remaining,c.dispatched,c.calls,c.blocks⟩⟩
  else CSource.ReleasePublic.zero

private theorem decode_zero : decode 0=CSource.ReleasePublic.zero := by decide +kernel

private theorem expr_eq (a : BVExpr.Assignment) :
    decode (expression.eval a) = observation ((a.get 0).bv.truncate 65) ((a.get 1).bv.truncate 128) (((a.get 2).bv.truncate 1).getLsbD 0) := by
  let e := (a.get 0).bv.truncate 65
  let v := (a.get 1).bv.truncate 128
  let o := (a.get 2).bv.truncate 1
  let z : UInt32 := ⟨e.extractLsb' 32 32⟩
  let b : UInt32 := ⟨e.extractLsb' 0 32⟩
  let c := ExecMeter.unpack v
  have flag : (e.extractLsb' 64 1).getLsbD 0 = e.getLsbD 64 := by simp
  have ext : o.extractLsb' 0 32 = BitVec.ofNat 32 (o.getLsbD 0).toNat := by
    have bit : ∀ x : BitVec 1, x.extractLsb' 0 32 = BitVec.ofNat 32 (x.getLsbD 0).toNat := by decide
    exact bit o
  have input : (spentInput (.var 0) (.var 1) (.var 2)).eval a = ReceiptProgram.encode z b c.remaining (o.getLsbD 0) := by
    simp only [spentInput,BVExpr.eval_append,BVExpr.eval_extract,BVExpr.eval_var,ReceiptProgram.encode]
    exact congrArg (fun top : BitVec 32 => top ++ (c.remaining.toBitVec ++ (b.toBitVec ++ z.toBitVec))) ext
  have amount := ReceiptProgram.calculate_eq _ a z b c.remaining (o.getLsbD 0) input
  rw [expression,HeaderFacts.select_eq]
  simp only [CompiledMerkle.flag,BVExpr.eval_extract,BVExpr.eval_var,BVExpr.eval_append,BVExpr.eval_const,amount]
  change decode (if (e.extractLsb' 64 1).getLsbD 0 then _ else _) = observation e v _
  rw [flag]
  cases h : e.getLsbD 64 with
  | false => simp only [Bool.false_eq_true,if_false,observation,h]; exact decode_zero
  | true => simp only [if_true,decode_valid,observation,h]; rfl

theorem body_eq (p : Ports n) (src : Layout n frame) (scratch : Layout count frame)
    (out : Layout 161 frame) (f : Frame frame)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (off : ∀ i, out.localPin (scratch.pin i) = none) :
    ∃ g, run (body p src scratch out) f = some g ∧
      decode (bits (out.get g)) = observation (bits (fun i => src.get f (p.entry i)))
        (bits (fun i => src.get f (p.counters i))) (src.get f p.overflow) ∧
      ∀ j, out.localPin j=none → scratch.localPin j=none → g j=f j := by
  let a := PortProgram.assign (src.get f) (ports p)
  obtain ⟨g,h,pins,rest⟩ := Circuit.call_eq expression src scratch out (PortProgram.wire (ports p)) f a
    apart off (PortProgram.wire_eq _ _)
  refine ⟨g,h,?_,rest⟩
  have answer : bits (out.get g) = expression.eval a :=
    BitVec.eq_of_getLsbD_eq fun i hi => (bits_at _ ⟨i,hi⟩).trans (pins ⟨i,hi⟩)
  rw [answer,expr_eq]
  apply congrArg (observation _ _)
  exact bits_at (fun _ : Fin 1 => src.get f p.overflow) ⟨0,by decide⟩

end RegScript.NanoBase.FinalReceipt
