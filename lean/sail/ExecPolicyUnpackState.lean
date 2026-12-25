import ExecPolicyUnpackCode
import WalkExecAllPackModel

/-! UNPACK reuses the kind and reader registers for data. Only
  the machine and destination remain live through conversion. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unpack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier WalkBatch.Preflight.Replay

structure Live (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 8 = v 10
  dest : w 9 = v 13

def Prepared (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (price : Nat) (x : UInt64) :=
  ∃ fuel w, Live domain v w pc m ∧ w 10 = price ∧ w 18 = x.toNat ∧
    Link.AtPC text domain s fuel (policy+1235) w m

def Converted (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (price : Nat) (value : Option UInt64) :=
  match value with
  | none => Answer text domain s v pc m false
  | some x => Prepared text domain s v pc policy m price x

def Scratch (v : Registers) (a m : RAM) :=
  ∀ i, i < base v+544 ∨ base v+569 ≤ i → a i = m i

variable {domain : Nat → Prop} {v w t : Registers} {pc : Nat} {m a z : RAM}

theorem Live.put (live : Live domain v w pc m) (i x : Nat) (allowed : 10 ≤ i ∧ i ≤ 20 ∨ i = 1) :
    Live domain v (RV64.put w i x) pc m := by
  refine ⟨live.toFrame.put _ _ ?_, (if_neg (by omega)).trans live.machine,
    (if_neg (by omega)).trans live.dest⟩
  simp [volatile, slots]
  omega

theorem Live.keep (live : Live domain v w pc m) (held : Preserved w t)
    (same : Scratch v a m) : Live domain v t pc a :=
  ⟨live.toFrame.keep held (fun i lo _ => same i (by omega)),
    (held 8 rfl).trans live.machine, (held 9 rfl).trans live.dest⟩

theorem Live.active (active : Active domain v w pc m) : Live domain v w pc m :=
  ⟨active.toFrame, active.machine, active.dest⟩

theorem Scratch.trans (last : Scratch v z a) (first : Scratch v a m) : Scratch v z m :=
  fun i away => (last i away).trans (first i away)

theorem Live.offset (live : Live domain v w pc m) (i : Nat) (bound : i ≤ 576) :
    rv.plus (w 2) i = base v + i := by
  have := live.stack.top
  have := live.stack.fits 2
  rw [live.sp]
  exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unpack
