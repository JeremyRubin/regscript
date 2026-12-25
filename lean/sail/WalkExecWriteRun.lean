import WalkExecWriteMemory

/-! Compose the two successful register destinations with the linear
  visitor loop. A wide ordinary value needs the separate store
  callback contract. Shadow slots always have capacity 520. -/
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

structure WriteCode (text : List Nat) (l : Site) (writePC cell : Nat) : Prop where
  payment : Batch.Payment (loadLinked text 0) l writePC
  route : Batch.RegisterPath (loadLinked text 0) writePC cell
  layout : CellWrite.Layout (loadLinked text 0) cell
  select : CellWrite.Select (loadLinked text 0) cell
  shadow : CellWrite.ShadowCode (loadLinked text 0) cell
  resident : CellWrite.ResidentCode (loadLinked text 0) cell

def WriteSource (domain : Nat → Prop) (v : Registers) (p n : Nat) :=
  n ≠ 0 → p+n ≤ 2^64 ∧ Mapped domain n p ∧ OutsideWrite v p n

theorem Writer.write (visit : Writer v w)
    (arg : Batch.AtWrite text domain s l cell w backPC (poolBase v) index (row v id.toNat) p n m t)
    (entry : DequeCaller domain v caller pc) (space : RegisterSpace domain v workspace width)
    (code : WriteCode text l writePC cell) (image : Link.Image text)
    (fields : RegisterFields v m workspace width) (source : WriteSource domain v p n)
    (small : index < 15) (bound : n ≤ 520) (fits : ordinarySlot v m index → n ≤ width) :
    Link.ThroughMoves text domain
      (CellWrite.Wrote text domain t (l.start+95) (registerRAM v t m workspace width index p n)) s := by
  have sp := arg.active.frame.top
  have src : n ≠ 0 → CellWrite.Region domain t p n := by
    intro live
    obtain ⟨room, mapped, away⟩ := source live
    exact visit.region sp room mapped away
  have top : t 2 ≤ v 2 := by have := visit.stack; omega
  have req := visit.request entry space.toWriteSpace arg small bound fields.pool rfl
  obtain ⟨_, hit⟩ := arg.hit
  unfold registerRAM
  split
  · rename_i ordinary
    have region := visit.region sp space.roomEnd space.mapped space.away
    exact code.resident.run code.layout code.select image hit req
      (fields.residentTarget entry top region space.bound) src ordinary (fits ordinary)
  rename_i preserved
  exact code.shadow.run code.layout code.select image hit req (fields.shadowTarget entry top)
    src preserved

def Written (text : List Nat) (domain : Nat → Prop) (l : Site) (v w : Registers) (backPC : Nat)
    (m : RAM) (workspace width index p n count : Nat) (id arity : UInt8) (back : Cpu) :=
  ∃ t fuel r, t 2+176 = w 2 ∧
    Batch.Iteration text domain back l w backPC (poolBase v) (row v id.toNat) fuel count arity r
      (registerRAM v t m workspace width index p n)

theorem Writer.advance (visit : Writer v w)
    (arg : Batch.AtWrite text domain s l writePC w backPC (poolBase v) index (row v id.toNat) p n m r)
    (entry : DequeCaller domain v caller pc) (space : RegisterSpace domain v workspace width)
    (code : WriteCode text l writePC cell) (image : Link.Image text)
    (ops : Batch.ArgumentCode text l reader take)
    (fields : RegisterFields v m workspace width) (source : WriteSource domain v p n)
    (small : index < 15) (bound : n ≤ 520) (fits : ordinarySlot v m index → n ≤ width)
    (selection : Selection v m id arity) (remaining : index + (count+1) = arity.toNat) :
    Link.ThroughMoves text domain (Written text domain l v w backPC m workspace width index p n
      count id arity) s := by
  obtain ⟨t, call⟩ := arg.cellEntry code.route image small bound
  have sp := call.active.frame.top
  obtain ⟨kept, arityValue⟩ := visit.held (p := p) space sp small bound fits selection
  apply (visit.write call entry space code image fields source small bound fits).map
  rintro back ⟨_, u, held, one, hit⟩
  have step := call.resume code.payment image ops hit held kept remaining
    (visit.arityFields entry selection).field arityValue
  rw [if_neg (show u 10 ≠ 0 by omega)] at step
  obtain ⟨_, done⟩ := step
  exact ⟨t, _, _, sp, done⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
