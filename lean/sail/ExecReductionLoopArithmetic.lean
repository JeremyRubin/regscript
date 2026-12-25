import ExecReductionLoopStep
import ExecReductionHamming

/-! Straight-line dot product, nonzero difference and bit count.
  The reduction bound keeps the result in one register. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 120000

open ReleaseReduction

variable {domain : Nat → Prop} {w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {start fuel acc : Nat} {x y : UInt8} {xs : List UInt8}

private theorem dotStep (operand : w 17 = y.toNat) (total : w 14 = acc)
    (bound : ReleaseReduction.step .dot acc (x,y) < 2^32) :
    Applied .dot w (dotRegs rv w x.toNat) (ReleaseReduction.step .dot acc (x,y)) := by
  have prod := Nat.mul_le_mul (Nat.le_of_lt y.toNat_lt) (Nat.le_of_lt x.toNat_lt)
  change acc+x.toNat*y.toNat < 2^32 at bound
  have result : rv.plus (rv.mul (w 17) x.toNat) (w 14) = acc+x.toNat*y.toNat := by
    rw [operand, total]
    change (y.toNat*x.toNat % 2^64 + acc) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : y.toNat*x.toNat < 2^64), Nat.mul_comm y.toNat,
      Nat.add_comm _ acc, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, rfl, rfl, result, result⟩
  intro i h5 h13 h14 h16 h17
  simp only [dotRegs, put, h5, h13, h14, h16, h17, ↓reduceIte]

private theorem l0Step (operand : w 17 = y.toNat) (total : w 14 = acc)
    (bound : ReleaseReduction.step .l0 acc (x,y) < 2^32) :
    Applied .l0 w (l0Regs rv w x.toNat) (ReleaseReduction.step .l0 acc (x,y)) := by
  have nz : rv.ltU 0 (rv.xor x.toNat (w 17)) = if x.toNat = y.toNat then 0 else 1 := by
    rw [operand]
    change sltu 0 (x.toNat ^^^ y.toNat) = _
    by_cases h : x.toNat = y.toNat
    · simp [sltu, h]
    have ne : x.toNat ^^^ y.toNat ≠ 0 := by
      intro eq
      apply h
      have back := congrArg (· ^^^ y.toNat) eq
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using back
    rw [sltu, if_pos (Nat.pos_of_ne_zero ne), if_neg h]
  have result : rv.plus (w 14) (rv.ltU 0 (rv.xor x.toNat (w 17))) = ReleaseReduction.step .l0 acc (x,y) := by
    rw [total, nz]
    exact Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide : 2^32 < 2^64))
  refine ⟨?_, rfl, rfl, result, result⟩
  intro i h5 h13 h14 h16 h17
  simp only [l0Regs, put, h5, h13, h14, h16, h17, ↓reduceIte]

private theorem hammingStep (operand : w 17 = y.toNat) (total : w 14 = acc)
    (bound : ReleaseReduction.step .hamming acc (x,y) < 2^32) :
    Applied .hamming w (hammingRegs rv w x.toNat) (ReleaseReduction.step .hamming acc (x,y)) := by
  have result : rv.plus (pop rv x.toNat (w 17)) (w 14) = ReleaseReduction.step .hamming acc (x,y) := by
    rw [operand, total, pop_eq]
    exact (congrArg (· % 2^64) (Nat.add_comm _ acc)).trans
      (Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide : 2^32 < 2^64)))
  have fields (op : Alu) :
      let t := hammingRegs op w x.toNat
      Stable w t ∧ t 13 = op.plus (w 13) 1 ∧ t 16 = op.plus (w 16) 1 ∧
        t 14 = op.plus (pop op x.toNat (w 17)) (w 14) := by
    refine ⟨?_, rfl, rfl, rfl⟩
    intro i h5 h13 h14 h16 h17
    simp only [hammingRegs, put, h5, h13, h14, h16, h17, ↓reduceIte]
  obtain ⟨same, left, right, val⟩ := fields rv
  exact ⟨same, left, right, val.trans result, val.trans result⟩

theorem Arithmetic.run {mode : Mode} (code : Arithmetic (loadLinked text 0) start)
    (image : Link.Image text) (kind : mode = .dot ∨ mode = .l0 ∨ mode = .hamming)
    (hit : Link.AtPC text domain s fuel (start+body mode) w m)
    (source : SourceOp.Borrow domain m (w 13) (x::xs))
    (rhs : w (operand mode) = y.toNat) (total : w (accumulator mode) = acc)
    (bound : ReleaseReduction.step mode acc (x,y) < 2^32) :
    Stepped text domain s start mode w m (ReleaseReduction.step mode acc (x,y)) := by
  obtain ⟨mapped, byte⟩ := firstByte source
  rcases kind with rfl|rfl|rfl
  · refine ⟨_, fuel+5, dotStep rhs total bound, ?_⟩
    apply hit.then_segment image (by decide)
    rw [body, code.dot]
    exact Link.Reaches.load mapped byte (Link.Reaches.tail _ _ _ _)
  · refine ⟨_, fuel+6, l0Step rhs total bound, ?_⟩
    apply hit.then_segment image (by decide)
    rw [body, code.l0]
    exact Link.Reaches.load mapped byte (Link.Reaches.tail _ _ _ _)
  refine ⟨_, fuel+15, hammingStep rhs total bound, ?_⟩
  apply hit.then_segment image (by decide)
  rw [body, code.hamming]
  exact Link.Reaches.load mapped byte (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
