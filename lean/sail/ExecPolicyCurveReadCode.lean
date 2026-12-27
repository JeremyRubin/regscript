import ExecPolicyPairMemory
import VerifierOperandReader

/-! LOADCURVE saves the descriptor's start in s1 in place of the
  unused destination. The machine and reader remain in s0 and s3. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve

noncomputable section

structure Live (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 8 = v 10
  reader : w 19 = v 11

theorem Live.keep {domain : Nat → Prop} {v w t : Registers} {pc : Nat} {m a : RAM}
    (live : Live domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+576 ≤ k → k < v 2 → a k = m k) : Live domain v t pc a :=
  ⟨live.toFrame.keep regs same, (regs 8 rfl).trans live.machine, (regs 19 rfl).trans live.reader⟩

def args (op : Alu) (w : Registers) (pos : Nat) :=
  put (put (put w 9 pos) 11 (op.plus (w 2) 560)) 10 (op.plus (w 19) 0)

structure ReadCode (text bytes : List Nat) (addr policy byte : Nat) : Prop where
  target : ∀ {domain m}, Link.Rodata domain addr bytes m →
    Target domain m policy ⟨35, by decide⟩ 362
  setup : ∀ op w, runSegment (loadLinked text 0) op 5 (policy+362) w =
    .read 8 (op.plus (w 19) 16) fun pos =>
      runSegment (loadLinked text 0) op 2 (policy+365) (args op w pos)
  call : Replay.callTarget (loadLinked text 0) (policy+365) = some (address byte)
  status : ∀ w, runSegment (loadLinked text 0) rv 1 (policy+367) w =
    if w 10 = 0 then .tail (address (policy+855)) w else .tail (address (policy+368)) w
  width : ∀ w, runSegment (loadLinked text 0) rv 2 (policy+368) w =
    .read 1 (rv.plus (w 2) 560) fun width =>
      let t := put w 10 width
      if width = 0 then .tail (address (policy+701)) t else .tail (address (policy+370)) t
  bound : ∀ w, runSegment (loadLinked text 0) rv 2 (policy+370) w =
    let t := put w 11 66
    if 66 < w 10 then .tail (address (policy+854)) t else .tail (address (policy+372)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve
