import BatchInvokeEnter

/-! Join the inlined call from the argument-loop exit to its caller.
  The bounds reflect the release stack order, with descriptors below
  the call count and return frames above the execution reader. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel origin table : Nat}
  {count : Nat} {live peak : RoutineDepth.Frames}
variable {first len pos size : Nat}

structure Target (v : Registers) (m : RAM) (d ptr table n p size : Nat) : Prop where
  stack : v 2 ≤ d
  low : ptr+16 ≤ d+1848
  high : d+1876 ≤ v 11
  returns : v 11+472 ≤ table
  room : table+16*n+16 ≤ 2^64
  address : readLE m 8 (d+1856) = table
  body : readLE m 8 ptr = p
  length : readLE m 8 (ptr+8) = size

def pushedReader (v : Registers) (m : RAM)
    (d table n first len pos depth p size : Nat) :=
  let a := storeLE m 4 (d+1848) (n+1)
  let b := saveReader a (table+16*n) first len pos depth (decide (v 12 = 0x5d))
  enterReader b (v 11) p size

private theorem Target.snapshot (target : Target v m d ptr table n p size)
    (fields : Invocation domain v m d ptr n count live peak)
    (caller : Snapshot domain v m origin first len pos (live.loops+live.branches))
    (above : d+1876 ≤ v 10) :
    Snapshot domain v (storeLE m 4 (d+1848) (n+1)) origin first len pos
      (live.loops+live.branches) := by
  have := target.high
  refine ⟨fields.machine, fields.machineAt, caller.reader, caller.readerAt, ?_, ?_, ?_, ?_,
    caller.bounds⟩
  all_goals rw [read_disjoint _ _ _ _ _ _ (by omega)]
  · exact caller.program
  · exact caller.data
  · exact caller.length
  · exact caller.cursor

theorem CanPush.enter (ready : CanPush text domain s l v pc d ptr m n (live.loops+live.branches))
    (run : Invoke text l) (fields : Invocation domain v m d ptr n count live peak)
    (caller : Snapshot domain v m origin first len pos (live.loops+live.branches))
    (target : Target v m d ptr table n p size)
    (above : d+1876 ≤ v 10) (small : n < count) :
    CallResult text domain s v pc
      (pushedReader v m d table n first len pos (live.loops+live.branches) p size) true := by
  have := fields.bounded
  have := target.low
  have := target.high
  have := target.returns
  have := target.stack
  obtain ⟨_, slot, level, index, tab⟩ := ready.reserve run (by omega) fields.pool target.stack
    (fun k lo hi => fields.poolAt k (by omega) (by omega)) target.address
  obtain ⟨_, saved⟩ := slot.save run (target.snapshot fields caller above) level index tab
    target.room (by omega)
  apply saved.enter run caller.reader (by omega) (by have := fields.descriptor; omega)
    (fun k lo hi => fields.descriptorAt k (by omega) (by omega))
  · refine (read_same _ _ ?_).trans target.body
    intro k lo hi
    rw [saveReader.keep (by omega), store_outside _ _ _ _ _ (by omega)]
  · refine (read_same _ _ ?_).trans target.length
    intro k lo hi
    rw [saveReader.keep (by omega), store_outside _ _ _ _ _ (by omega)]

theorem Invoke.run (run : Invoke text l) (h : InCall text domain s v w pc d ptr m (l.start+97))
    (fields : Invocation domain v m d ptr n count live peak)
    (caller : Snapshot domain v m origin first len pos (live.loops+live.branches))
    (target : n < count → Target v m d ptr table n p size)
    (above : d+1876 ≤ v 10) (exec : v 13 = 0) (flag : inDefinition v m = 0) :
    if admitted n count live peak then
      CallResult text domain s v pc
        (pushedReader v m d table n first len pos (live.loops+live.branches) p size) true
    else CallResult text domain s v pc m false := by
  obtain ⟨_, check⟩ := run.enter h fields exec flag
  have guards := run.guard check fields
  split
  · rename_i pass
    rw [if_pos pass] at guards
    exact guards.enter run fields caller (target pass.1) above pass.1
  rename_i stop
  rw [if_neg stop] at guards
  exact guards

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
