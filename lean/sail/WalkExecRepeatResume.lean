import WalkExecRepeatEnd

/-! Return to the parent after the last visit. Earlier visits keep
  the loop frame and read the same body with one fewer visit left. -/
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

theorem AtWalk.repeatLeave
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls (cur.bodyEnd x) fs)
    (code : Continuations text start) (driver : DriverCode text site start l)
    (entry : DequeCaller domain v caller pc)
    (data : LiveFrames v m (cur.bodyEnd x) (repeatFrame cur x ids 0 :: frames) (ord.toNat::ids))
    (valid : (cur.repeatTail x).valid program) :
    ∃ a, ControlWrites v a m ∧ AtLoop text domain s v caller pc a site owner ∧
      ExecutionState domain v a (caller 11) program count addr bytes work calls (cur.repeatTail x) fs ∧
      LiveFrames v a (cur.repeatTail x) frames ids ∧
      (Inactive v m (ord.toNat::ids) → Inactive v a ids) := by
  refine walk.resume driver.status driver.image entry data rfl rfl valid ?_ ?_ ?_ ?_
    (fun atEnd => atEnd.leave code)
  · exact Nat.succ.inj data.level
  · simpa [loops, List.countP_cons, repeatFrame] using data.count
  · exact Nat.le_of_lt data.limited
  simpa [ifs, repeatFrame] using data.branches

theorem AtWalk.repeatRewind
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls (cur.bodyEnd x) fs)
    (code : Continuations text start) (driver : DriverCode text site start l)
    (entry : DequeCaller domain v caller pc)
    (data : LiveFrames v m (cur.bodyEnd x) (repeatFrame cur x ids (left+1) :: frames) (ord.toNat::ids))
    (positive : x.width.toNat ≠ 0) :
    ∃ a, ControlWrites v a m ∧
      AtWalk text domain s v caller pc a site start owner program count addr bytes
        work calls (cur.repeatBody x) fs ∧
      LiveFrames v a (cur.repeatBody x) (repeatFrame cur x ids left :: frames)
        ((ord+1).toNat::ids) := by
  have more : (cur.repeatBody x).pos < (cur.repeatBody x).len := by
    simp only [Suspended.repeatBody, Prefix.stop]
    omega
  have valid : (cur.repeatBody x).valid program := ⟨Nat.le_of_lt more, walk.2.driver.bounds.2⟩
  have countEq : loops (repeatFrame cur x ids left :: frames) = ((ord+1).toNat::ids).length := by
    simpa [loops, List.countP_cons, repeatFrame] using data.count
  have branches : ifs (repeatFrame cur x ids left :: frames) ≤ 32 := by
    simpa [ifs, repeatFrame] using data.branches
  obtain ⟨a, same, loop, state, live, _⟩ := walk.resume (f := cur.repeatBody x)
    (next := repeatFrame cur x ids left :: frames) driver.status driver.image entry data
    rfl rfl valid data.level countEq data.limited branches (fun atEnd => atEnd.rewind code)
  exact ⟨a, same, loop.unread driver entry state more, live⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
