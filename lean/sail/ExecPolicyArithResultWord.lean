import ExecPolicyArithResultMemory

/-! The word operations wrap at 64 bits. Their output lives in
  the eight stack bytes starting sixteen bytes above sp. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel addr : Nat} {kind : UInt8} {x y : UInt64}

def Prepared (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (out : Bytes) :=
  ∃ n t a, Frame domain v t pc a ∧ t 8 = v 10 ∧ t 9 = v 13 ∧
    SourceOp.Borrow domain a (base v+16) out ∧ out.length = 8 ∧
    (∀ k, k < base v+16 ∨ base v+24 ≤ k → a k = m k) ∧
    Link.AtPC text domain s n (policy+287) t a

theorem Prepared.word {n : Nat} {highFirst : Bool}
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (hit : Link.AtPC text domain s fuel (policy+287) w (output v m n highFirst)) :
    Prepared text domain s v pc policy m (ReleaseWords.word n) :=
  ⟨_, w, _, frame.keep (.refl w) (fun _ lo _ => output.keep (by omega)),
    machine, dst, output.value frame.stack, by simp [ReleaseWords.word],
    fun _ away => output.keep away, hit⟩

theorem stackOffset (frame : Frame domain v w pc m) (i : Nat) (within : i ≤ 23) :
    rv.plus (w 2) i = base v + i := by
  have := frame.stack.top
  have := frame.stack.fits 2
  rw [frame.sp]
  exact Nat.mod_eq_of_lt (by omega)

private theorem emit.reaches (frame : Frame domain v w pc m) (n : Nat) (t : Registers) :
    Link.Reaches domain (emit rv (w 2) n (.tail (address (policy+287)) t)) m
      ⟨address (policy+287), t, output v m n false⟩ := by
  unfold emit
  rw [stackOffset frame 16 (by decide), stackOffset frame 17 (by decide),
    stackOffset frame 18 (by decide), stackOffset frame 19 (by decide),
    stackOffset frame 20 (by decide), stackOffset frame 21 (by decide),
    stackOffset frame 22 (by decide), stackOffset frame 23 (by decide)]
  iterate 8 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

theorem ResultCode.add (code : ResultCode (loadLinked text 0) bytes addr policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1033) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (left : w 20 = x.toNat) (right : w 19 = y.toNat) :
    Prepared text domain s v pc policy m (ReleaseWords.word (x.toNat+y.toNat)) := by
  let n := (x.toNat+y.toNat)%2^64
  have sum : rv.plus (w 19) (w 20) = n := by
    rw [right, left]
    exact congrArg (· % 2^64) (Nat.add_comm y.toNat x.toNat)
  have step : Link.AtPC text domain s (fuel+17) (policy+287) (sumRegs rv w n)
      (output v m n false) := by
    apply hit.then_segment image (by decide)
    rw [code.sum, sum]
    exact emit.reaches frame n _
  have held (op : Alu) (num : Nat) : Frame domain v (sumRegs op w num) pc m := by
    unfold sumRegs
    iterate 8 refine Frame.put ?_ _ _ (by decide)
    exact frame
  rw [← output.word_mod]
  exact Prepared.word (held rv n) machine dst step

theorem ResultCode.sub (code : ResultCode (loadLinked text 0) bytes addr policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1162) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (left : w 20 = x.toNat) (right : w 19 = y.toNat) :
    Prepared text domain s v pc policy m (ReleaseWords.word (x-y).toNat) := by
  have diff : rv.minus (w 20) (w 19) = (x-y).toNat := by
    rw [right, left, UInt64.toNat_sub]
    change (x.toNat + 2^64 - y.toNat) % 2^64 = _
    rw [Nat.add_sub_assoc (Nat.le_of_lt y.toNat_lt), Nat.add_comm x.toNat]
  have step : Link.AtPC text domain s (fuel+17) (policy+287) (diffRegs rv w (x-y).toNat)
      (output v m (x-y).toNat false) := by
    apply hit.then_segment image (by decide)
    rw [code.difference, diff]
    exact emit.reaches frame _ _
  have held (op : Alu) (num : Nat) : Frame domain v (diffRegs op w num) pc m := by
    unfold diffRegs
    iterate 8 refine Frame.put ?_ _ _ (by decide)
    exact frame
  exact Prepared.word (held rv (x-y).toNat) machine dst step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
