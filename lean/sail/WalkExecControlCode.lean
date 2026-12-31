import VerifierTake
import WalkExecChargedRun
import WalkExecRepeatResume

/-! Use the same cost and continuation contract for an ordinary
  instruction and a loop header. The linked code is fixed across
  visits while the live reader and control stack change. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site}
variable {j left pos width parent value : Nat} {b : RAM} {t : Cpu}
  {next : List Saved} {outer : List Nat}
variable {origin : Nat}
variable {cost ticks rest more depth : Nat} {policy take : Nat}
  {p q : RAM → Work → UInt32 → Prop}

structure ControlCode (text bytes : List Nat) (addr site start : Nat) (l : Site)
    (policy take reader : Nat) : Prop where
  headers : Headers text bytes addr start
  layout : Layout text start l
  effect : EffectCode text bytes addr start policy
  policyEntry : PolicyOp.Entry (loadLinked text 0) policy
  takeLeaf : Link.Leaf text take rsTakeBytes
  driver : DriverCode text site start l
  finish : ExecFinish text site start
  enter : LoopStep text start reader
  resume : Continuations text start

abbrev AtRange (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc site start owner : Nat) (program : List UInt8) (count addr : Nat) (bytes : List Nat)
    (cur : Suspended) (fs : List Suspended) (frames : List Saved) (ids : List Nat)
    (m : RAM) (work : Work) (calls : UInt32) :=
  AtWalk text domain s v caller pc m site start owner program count addr bytes work calls cur fs ∧
    LiveFrames v m cur frames ids

/-- A condition on the original state can be carried through any
    number of steps. Immediate-only clients need no initial flag. -/
def WithInactive (track : Prop) (v : Registers) (ids : List Nat)
    (p : RAM → Work → UInt32 → Prop) (m : RAM) (u : Work) (c : UInt32) :=
  p m u c ∧ (track → Inactive v m ids)

theorem AtRange.repeatStart
    (before : AtRange text domain s v caller pc site start owner program count addr bytes cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (room : ids.length < 4) (head : cur.rest program = 0x50::bs)
    (parsed : readLoop bs = some x) (positive : x.width.toNat ≠ 0) :
    ChargedRun text domain s v caller pc m site owner work calls (VM.units x.width.toNat+1) 1
      (AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.repeatBody x) fs (repeatFrame cur x ids x.last.toNat :: frames) (0::ids)) := by
  have start := before.1.repeatStart code.headers code.enter code.driver code.finish
    entry before.2 head
  rw [ChargedRun]
  by_cases empty : work.remaining.toNat = 0
  · rw [if_pos (.inl empty)] at start
    rw [if_neg (by omega)]
    exact start
  rw [if_neg (by omega), parsed] at start
  dsimp only at start
  split
  · rw [if_neg (by omega)] at start
    obtain ⟨a, same, walk, live, _⟩ := start
    exact ⟨a, same.range, walk, live⟩
  rw [if_pos (by omega)] at start
  exact start

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
