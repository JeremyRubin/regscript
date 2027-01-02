import WalkAluStatus
import WalkAluLoads

/-! A missing field returns INVALID. The two byte reads use distinct scratch cells below the saved registers. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

theorem Reader.right (r : Reader text start site byte) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+15) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+240))
    (input : OperandReader (v 12) p len a bs) (mode : w 18 ≠ 0) (rd : w 19 = v 12)
    (left : readLE a 1 (layout.bottom v+39) = x.toNat) :
    OperandStep text domain s v pc p len m (scanned (x::bs)) := by
  have := layout.top h
  have := layout.below h
  have := h.reader
  have := h.top
  have : layout.size = 80 := rfl
  obtain ⟨_, t, live, status, back, rest, flag, _, _⟩ := r.openRight h hit n input rd
  have test := r.code.rightOK t
  cases bs with
  | nil =>
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    have out := r.finish h (back.then_tail r.leaf.toImage (by decide) test) live link
    rw [zero] at out
    exact ⟨_, live.same, out⟩
  | cons y tail =>
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    refine r.classify h (back.then_tail r.leaf.toImage (by decide) test) live link rest
      (fun eq => mode (flag.symm.trans eq)) ?_ (read_store _ _ _ _ y.toNat_lt)
    dsimp only [operandByteRAM, OperandReader.advance]
    rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact left

theorem Reader.read (r : Reader text start site byte) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel site u a)
    (frame : Frame domain v pc u a) (link : u 1 = address (start+240))
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : u 11 = v 12) (mode : u 13 = v 11) (scan : v 11 ≠ 0) :
    OperandStep text domain s v pc p len m (scanned bs) := by
  obtain ⟨_, t, live, status, back, rest, flag, reader, _, _⟩ :=
    r.openLeft h hit frame input same rd mode
  have test := r.code.leftOK t
  cases bs with
  | nil =>
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    have out := r.finish h (back.then_tail r.leaf.toImage (by decide) test) live link
    rw [zero] at out
    exact ⟨_, live.same, out⟩
  | cons x tail =>
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    have active : t 18 ≠ 0 := fun z => scan (flag.symm.trans z)
    exact r.right h (back.then_tail r.leaf.toImage (by decide) test) live link rest active
      reader (read_store _ _ _ _ x.toNat_lt)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
