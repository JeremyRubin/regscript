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

private theorem wordRoom (frame : Frame domain v w pc m) : base v+24 < 2^64 := by
  have := frame.stack.top
  have := frame.stack.fits 2
  omega

def Prepared (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (out : Bytes) :=
  ∃ n t a, Frame domain v t pc a ∧ t 8 = v 10 ∧ t 9 = v 13 ∧
    SourceOp.Borrow domain a (base v+16) out ∧ out.length = 8 ∧
    (∀ k, k < base v+16 ∨ base v+24 ≤ k → a k = m k) ∧
    Link.AtPC text domain s n (policy+214) t a

theorem Prepared.word {n : Nat} {highFirst : Bool}
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (hit : Link.AtPC text domain s fuel (policy+214) w (output (base v) m n highFirst)) :
    Prepared text domain s v pc policy m (ReleaseWords.word n) :=
  ⟨_, w, _, frame.keep (.refl w) (fun _ lo _ => output.keep (by omega)),
    machine, dst, output.value (wordRoom frame)
      (fun k lo hi => frame.stack.mapped k (by omega) (by omega)),
    by simp [ReleaseWords.word], fun _ away => output.keep away, hit⟩

theorem stackOffset (frame : Frame domain v w pc m) (i : Nat) (within : i ≤ 23) :
    rv.plus (w 2) i = base v + i := by
  have := frame.stack.top
  have := frame.stack.fits 2
  rw [frame.sp]
  exact Nat.mod_eq_of_lt (by omega)

private theorem ResultCode.storeWord {n : Nat} (code : ResultCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1036) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (number : w 10 = n) :
    Prepared text domain s v pc policy m (ReleaseWords.word n) := by
  rw [← number]
  have step : Link.AtPC text domain s (fuel+16) (policy+214) (diffRegs rv w (w 10))
      (output (base v) m (w 10) false) := by
    apply hit.then_segment image (by decide)
    rw [code.store, frame.sp]
    exact emit.reaches (wordRoom frame) (Link.Reaches.tail _ _ _ _)
  have held : Frame domain v (diffRegs rv w (w 10)) pc m := by
    unfold diffRegs
    iterate 7 refine Frame.put ?_ _ _ (by decide)
    exact frame
  exact Prepared.word held machine dst step

theorem ResultCode.add (code : ResultCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+850) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (left : w 20 = x.toNat) (right : w 10 = y.toNat) :
    Prepared text domain s v pc policy m (ReleaseWords.word (x.toNat+y.toNat)) := by
  let n := (x.toNat+y.toNat)%2^64
  have sum : rv.plus (w 10) (w 20) = n := by
    rw [right, left]
    exact congrArg (· % 2^64) (Nat.add_comm y.toNat x.toNat)
  have next := hit.then_tail image (by decide) (code.sum rv w)
  rw [sum] at next
  rw [← output.word_mod]
  exact code.storeWord (n := n) image next (frame.put 10 n (by decide)) machine dst rfl

theorem ResultCode.sub (code : ResultCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1035) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (left : w 20 = x.toNat) (right : w 10 = y.toNat) :
    Prepared text domain s v pc policy m (ReleaseWords.word (x-y).toNat) := by
  have diff : rv.minus (w 20) (w 10) = (x-y).toNat := by
    rw [right, left, UInt64.toNat_sub]
    change (x.toNat + 2^64 - y.toNat) % 2^64 = _
    rw [Nat.add_sub_assoc (Nat.le_of_lt y.toNat_lt), Nat.add_comm x.toNat]
  have next := hit.then_tail image (by decide) (code.difference rv w)
  rw [diff] at next
  exact code.storeWord (n := (x-y).toNat) image next (frame.put 10 (x-y).toNat (by decide)) machine dst rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
