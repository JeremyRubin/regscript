import WalkExecCallStack
import BatchInvokeFields

/-! The visitor pushes onto the same deepest-first stack read by
  the main driver. Use the caller's actual BATCH flag and prove that
  all older rows and the saved outer registers survive. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {cur f : Suspended} {fs : List Suspended} {l : Site}
  {id : Nat} {live peak : RoutineDepth.Frames}

def suspendedCaller (w : Registers) (cur : Suspended) :=
  { cur with batch := decide (w 12 = 0x5d) }

def pushRAM (v w : Registers) (m : RAM) (n : Nat) (cur : Suspended) (p size : Nat) :=
  Batch.pushedReader w m (poolBase v) (returnBase v) n cur.first cur.len cur.pos cur.depth p size

theorem pushRAM.keep {k : Nat} (rd : w 11 = v 2+10088)
    (counter : k < v 2+10032 ∨ v 2+10036 ≤ k)
    (slot : k < returnAddress v n ∨ returnAddress v n+14 ≤ k)
    (reader : k < v 2+10088 ∨ v 2+10112 ≤ k) :
    pushRAM v w m n cur p size k = m k := by
  apply Batch.pushedReader.keep
  · exact counter
  · exact slot
  rw [rd]
  exact reader

theorem pushRAM.spills {k : Nat} (rd : w 11 = v 2+10088)
    (small : n < 255) (high : v 2+22472 ≤ k) :
    pushRAM v w m n cur p size k = m k := by
  have := returnAddress.bound (v := v) small
  exact pushRAM.keep rd (by omega) (by omega) (by omega)

theorem pushRAM.row (rd : w 11 = v 2+10088) (offset : cur.first < 2^32)
    (length : cur.len < 2^32) (pos : cur.pos < 2^32) (level : cur.depth < 256) :
    ReturnRow v (pushRAM v w m n cur p size) n (suspendedCaller w cur) := by
  let a := storeLE m 4 (poolBase v+1848) (n+1)
  let b := Batch.saveReader a (returnAddress v n) cur.first cur.len cur.pos cur.depth
    (decide (w 12 = 0x5d))
  have stored : ReturnRow v b n (suspendedCaller w cur) := by
    obtain ⟨ptr, len, cursor, depth, flag⟩ := Batch.saveReader.fields (p := returnAddress v n)
      (m := a) (batch := decide (w 12 = 0x5d)) offset length pos level
    exact ⟨ptr, len, cursor, depth, flag⟩
  apply stored.keep
  intro k lo hi
  unfold returnAddress returnBase at lo
  exact Batch.enterReader.keep (by omega)

theorem ReturnStack.push (stack : ReturnStack v m fs) (rd : w 11 = v 2+10088)
    (small : fs.length < 255) (offset : cur.first < 2^32) (length : cur.len < 2^32)
    (pos : cur.pos < 2^32) (level : cur.depth < 256) :
    ReturnStack v (pushRAM v w m fs.length cur p size) (suspendedCaller w cur::fs) := by
  have bounds := returnAddress.bound (v := v) small
  refine ⟨?_, (read_same _ _ ?_).trans stack.table, small, ?_⟩
  · exact Batch.pushedReader.incremented small (by rw [rd]; unfold poolBase; omega)
      (by rw [rd]; unfold returnBase; omega)
  · exact fun k lo hi => pushRAM.keep rd (by omega) (by omega) (by omega)
  rw [ReturnRows]
  refine ⟨pushRAM.row rd offset length pos level, stack.rows.keep ?_⟩
  unfold returnBase
  exact fun k lo hi => pushRAM.keep rd (by omega) (.inl hi) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
