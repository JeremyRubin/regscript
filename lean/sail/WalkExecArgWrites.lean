import WalkExecWriteRun

/-! Bound the effects of any number of argument reads, value debits
  and local register writes. Keep the lower end of the scratch area
  relative to the visitor so that a walk caller's spills survive. -/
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
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}

def ArgWrites (v w : Registers) (workspace width : Nat) (a m : RAM) :=
  ∀ k, (k < w 2-240 ∨ w 2 ≤ k) → (k < v 2+10058 ∨ v 2+10060 ≤ k) →
    (k < v 2+10104 ∨ v 2+10112 ≤ k) → (k < v 2+10560 ∨ v 2+18390 ≤ k) →
    (k < v 10+16 ∨ v 10+24 ≤ k) → (k < workspace+16 ∨ workspace+2046 ≤ k) →
    (k < workspace+4080 ∨ workspace+4080+15*width ≤ k) → a k = m k

theorem ArgWrites.refl : ArgWrites v w workspace width m m := fun _ _ _ _ _ _ _ _ => rfl

theorem ArgWrites.trans (later : ArgWrites v w workspace width z a)
    (first : ArgWrites v w workspace width a m) : ArgWrites v w workspace width z m :=
  fun k sp flags pos shadow cost lengths slots =>
    (later k sp flags pos shadow cost lengths slots).trans (first k sp flags pos shadow cost lengths slots)

theorem ArgWrites.words (visit : Writer v w) (space : WriteSpace domain v)
    (keep : ∀ k, (k < w 11+16 ∨ w 11+24 ≤ k) →
      (k < Batch.base w+64 ∨ Batch.base w+72 ≤ k) → a k = m k) :
    ArgWrites v w workspace width a m := by
  have := visit.reader
  have := visit.low
  have := space.room
  intro k sp _ pos _ _ _ _
  exact keep k (by omega) (by unfold Batch.base; omega)

theorem ArgWrites.span (visit : Writer v w) (space : WriteSpace domain v) :
    ArgWrites v w workspace width (Batch.subspan w p len n rest m) m := by
  have := visit.reader
  have := visit.low
  have := space.room
  intro k sp _ pos _ _ _ _
  exact Batch.subspan_outside _ _ _ _ _ _ _ (by omega) (by unfold Batch.base; omega)

theorem ArgWrites.charge (visit : Writer v w) :
    ArgWrites v w workspace width (receipt w m work) m := by
  intro k _ _ _ _ cost _ _
  exact receipt_outside _ _ _ _ (by rw [visit.machine]; exact cost)

theorem ArgWrites.write (visit : Writer v w) (space : WriteSpace domain v)
    (sp : t 2+176 = w 2) (small : index < 15) (bound : n ≤ 520)
    (fits : ordinarySlot v m index → n ≤ width) :
    ArgWrites v w workspace width (registerRAM v t m workspace width index p n) m := by
  have := visit.low
  have := space.room
  intro k scratch flags _ shadow _ lengths cells
  exact registerRAM.keep small bound fits (by omega) (by unfold CellWrite.base; omega)
    shadow flags (by omega) cells

structure ArgSpace (domain : Nat → Prop) (v : Registers) (workspace width p len : Nat) : Prop
    extends RegisterSpace domain v workspace width where
  machine : workspace+(4080+15*width) ≤ v 10 ∨ v 10+360 ≤ workspace
  nonnull : p ≠ 0
  outside : OutsideWrite v p len
  input : p+len ≤ v 10 ∨ v 10+360 ≤ p
  separate : p+len ≤ workspace ∨ workspace+(4080+15*width) ≤ p

theorem ArgWrites.localByte (writes : ArgWrites v w workspace width a m) (visit : Writer v w)
    (entry : DequeCaller domain v caller pc) (space : RegisterSpace domain v workspace width)
    (k : Nat) (lo : w 2 ≤ k) (hi : k < v 2+22576)
    (flags : k < v 2+10058 ∨ v 2+10060 ≤ k) (pos : k < v 2+10104 ∨ v 2+10112 ≤ k)
    (shadow : k < v 2+10560 ∨ v 2+18390 ≤ k) : a k = m k := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := visit.low
  have away := space.away
  unfold OutsideWrite at away
  exact writes k (.inr lo) flags pos shadow (by omega) (by omega) (by omega)

theorem ArgWrites.operands (writes : ArgWrites v w workspace width a m)
    (visit : Writer v w)
    (space : ArgSpace domain v workspace width p len) (k : Nat) (lo : p ≤ k) (hi : k < p+len) :
    a k = m k := by
  have := visit.stack
  have := visit.low
  have := space.room
  have := space.input
  have := space.separate
  have away := space.outside
  unfold OutsideWrite at away
  exact writes k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
