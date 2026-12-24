import WalkExecWriteFields

/-! Both register destinations retain the live visitor frame and the
  descriptor arity. Expose the exact spill and payload changes for
  subsequent argument reads. -/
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

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}

def ordinarySlot (v : Registers) (m : RAM) (index : Nat) :=
  2 ^ index &&& readLE m 2 (v 2+10056) = 0

instance (v : Registers) (m : RAM) (index : Nat) : Decidable (ordinarySlot v m index) := by
  unfold ordinarySlot
  infer_instance

def registerRAM (v t : Registers) (m : RAM) (workspace width index p n : Nat) :=
  let a := CellWrite.saved t m
  if ordinarySlot v m index then CellWrite.residentRAM a workspace width index p n
  else CellWrite.shadowRAM a (poolBase v) (v 2+10560) index p n (readLE m 2 (v 2+10058))

theorem registerRAM.keep {k : Nat} (small : index < 15) (bound : n ≤ 520)
    (fits : ordinarySlot v m index → n ≤ width) (room : 64 ≤ t 2)
    (spill : k < CellWrite.base t+8 ∨ t 2 ≤ k)
    (shadow : k < v 2+10560 ∨ v 2+18390 ≤ k) (flags : k < v 2+10058 ∨ v 2+10060 ≤ k)
    (lengths : k < workspace+2016 ∨ workspace+2046 ≤ k)
    (cells : k < workspace+4080 ∨ workspace+4080+15*width ≤ k) :
    registerRAM v t m workspace width index p n k = m k := by
  unfold registerRAM
  split
  · rename_i ordinary
    have := fits ordinary
    have := CellWrite.residentBound (width := width) small
    rw [CellWrite.residentRAM.keep (by unfold CellWrite.residentPtr; omega) (by omega)]
    exact CellWrite.saved.keep room spill
  rw [CellWrite.shadowRAM.keep (by unfold CellWrite.payload; omega) (by omega)
    (by unfold poolBase; omega)]
  exact CellWrite.saved.keep room spill

theorem Writer.unchanged (visit : Writer v w)
    (space : RegisterSpace domain v workspace width) (sp : t 2+176 = w 2)
    (small : index < 15) (bound : n ≤ 520) (fits : ordinarySlot v m index → n ≤ width)
    (k : Nat) (lo : t 2 ≤ k) (hi : k < v 2+10058) :
    registerRAM v t m workspace width index p n k = m k := by
  have := space.room
  have := visit.low
  have away := space.away
  unfold OutsideWrite at away
  exact registerRAM.keep small bound fits (by omega) (.inr lo) (.inl (by omega)) (.inl hi)
    (by omega) (by omega)

theorem Writer.held (visit : Writer v w) (space : RegisterSpace domain v workspace width)
    (sp : t 2+176 = w 2) (small : index < 15) (bound : n ≤ 520)
    (fits : ordinarySlot v m index → n ≤ width) (fields : Selection v m id arity) :
    let a := registerRAM v t m workspace width index p n
    Batch.WriteKept w a m ∧ readLE a 1 (row v id.toNat+26) = arity.toNat := by
  have := visit.stack
  have := id.toNat_lt
  have same := visit.unchanged (p := p) space sp small bound fits
  refine ⟨?_, (read_same _ _ ?_).trans fields.inputs⟩
  · intro k slot
    unfold Batch.base at slot
    exact same k (by omega) (by omega)
  intro k lo hi
  unfold row at lo hi
  exact same k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
