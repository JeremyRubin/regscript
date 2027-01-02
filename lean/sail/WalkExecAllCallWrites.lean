import WalkExecAllState
import WalkExecEnter
import WalkExecControlCode

/-! The driver changes return rows and reader state, but preserves control frames and data. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge Native.Execute

variable {domain : Nat → Prop} {v w parent : Registers} {pc n p len : Nat}
  {a m z : RAM} {cur next : Suspended} {saved : List Saved} {ids : List Nat}

/-- Includes the reset of both masks at the outermost return. -/
def CallWrites (v : Registers) (a m : RAM) :=
  ∀ i, (i < v 2-4016 ∨ v 2 ≤ i) → (i < v 2+10032 ∨ v 2+10036 ≤ i) →
    (i < v 2+10056 ∨ v 2+10060 ≤ i) → (i < v 2+10088 ∨ v 2+10112 ≤ i) →
    (i < v 2+18392 ∨ v 2+22472 ≤ i) → a i = m i

theorem CallWrites.driver (same : DriverWrites v a m) : CallWrites v a m :=
  fun i sp count flags reader _ => same i sp count flags reader

theorem CallWrites.push (reader : w 11 = v 2+10088) (small : n < 255) :
    CallWrites v (pushRAM v w m n cur p len) m := by
  have := returnAddress.bound (v := v) small
  exact fun i _ count _ rd slot => pushRAM.keep reader count (by omega) rd

theorem CallWrites.trans (later : CallWrites v z a) (earlier : CallWrites v a m) :
    CallWrites v z m :=
  fun i sp count flags rd slot =>
    (later i sp count flags rd slot).trans (earlier i sp count flags rd slot)

theorem CallWrites.machine (same : CallWrites v a m)
    (entry : DequeCaller domain v parent pc)
    (i : Nat) (lo : v 10 ≤ i) (hi : i < v 10+352) : a i = m i := by
  have := entry.top
  have := entry.machine
  have := entry.high
  exact same i (by omega) (by omega) (by omega) (by omega) (by omega)

theorem CallWrites.frames (same : CallWrites v a m)
    (entry : DequeCaller domain v parent pc)
    (live : LiveFrames v m cur saved ids) (depth : next.depth = cur.depth) :
    LiveFrames v a next saved ids := by
  refine ⟨depth.trans live.level, live.stack.keep live.small live.limited ?_,
    (read_same _ _ ?_).trans live.definition, live.count, live.limited, live.branches,
    fun nonempty => (read_same _ _ ?_).trans (live.active nonempty)⟩
  · intro i where_
    change (v 2+10088+24 ≤ i ∧ i < v 2+10088+472) ∨ i = v 10+64 at where_
    rcases where_ with loc | loc
    · exact same i (by omega) (by omega) (by omega) (by omega) (by omega)
    exact same.machine entry i (by omega) (by omega)
  · exact fun i lo hi => same i (by omega) (by omega) (by omega) (by omega) (by omega)
  exact fun i lo hi => same.machine entry i (by omega) (by omega)

theorem CallWrites.idle (same : CallWrites v a m)
    (entry : DequeCaller domain v parent pc) (idle : Inactive v m ids) : Inactive v a ids :=
  fun empty => (read_same _ _ (fun i lo hi =>
    same.machine entry i (by omega) (by omega))).trans (idle empty)

theorem CallWrites.caller {workspace width owner size : Nat}
    (same : CallWrites v a m) (kept : CallerBytes v workspace width owner size z m) :
    CallerBytes v workspace width owner size z a := by
  intro i live outside
  have := live.stack
  exact (same i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (kept i live outside)

theorem CallWrites.metadata {e : Main} {curve : VM.Domain} {cache : CSource.Sighash.Cache}
    (same : CallWrites e.v a m) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (old : Metadata e m curve cache) : Metadata e a curve cache := by
  refine old.keep ?_ ?_ (old.active.keep ?_ (same.caller (fun _ _ _ => rfl)))
    (old.cache.keep ?_)
  · exact fun i loc => same.machine entry i (by omega) (by omega)
  · exact fun i loc => same i (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact fun i lo hi => same.machine entry i (by omega) (by omega)
  exact fun i lo hi => same.machine entry i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
