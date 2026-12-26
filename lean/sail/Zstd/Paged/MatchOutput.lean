import Link.Effects
import RegScript.RVSlotMachine

/-! The paged output record has a fixed layout. Installation only
    changes the slot owner and the current-page pointer. The planner
    can also record a source page's latest use in a separate array. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

structure Output where
  ptr : Nat
  base : Nat
  start : Nat
  size : Nat
  last : Nat
  visit : Nat
  arg : Nat
  tape : ByteArray

def Output.slot (o : Output) (i : Nat) := RVSlot.optimized o.tape i

def Output.page (o : Output) (i : Nat) := o.base + o.slot i * 2048

def Output.address (o : Output) (pos : Nat) := o.page (pos/2048) + pos%2048

def Output.owner (o : Output) (i : Nat) := o.ptr+24+2 * o.slot i

def Output.install (o : Output) (m : RAM) (pos : Nat) :=
  let i := pos/2048
  if pos%2048 = 0 then
    storeLE (storeLE m 2 (o.owner i) i) 8 (o.ptr+152) (o.page i)
  else m

def Output.note (o : Output) (m : RAM) (pos dist : Nat) :=
  if o.last = 0 then m else storeLE m 2 (o.last+2*((pos-dist)/2048)) (pos/2048)

def Output.lastBytes (o : Output) := 2*((o.size+2047)/2048)

structure Output.Layout (domain : Nat → Prop) (o : Output) : Prop where
  limit : o.size ≤ 4000000
  recordTop : o.ptr+184 ≤ 2^64
  bufferTop : o.base+131072 ≤ 2^64
  tapeTop : o.start+o.tape.size ≤ 2^64
  lastTop : o.last ≠ 0 → o.last+o.lastBytes ≤ 2^64
  record : Mapped domain 184 o.ptr
  buffer : Mapped domain 131072 o.base
  tape : Mapped domain o.tape.size o.start
  last : o.last ≠ 0 → Mapped domain o.lastBytes o.last
  room : ∀ i, i*2048 < o.size → RVSlot.offset i + RVSlot.width i ≤ o.tape.size
  recordBuffer : o.ptr+184 ≤ o.base ∨ o.base+131072 ≤ o.ptr
  recordTape : o.ptr+184 ≤ o.start ∨ o.start+o.tape.size ≤ o.ptr
  recordLast : o.last ≠ 0 → o.ptr+184 ≤ o.last ∨ o.last+o.lastBytes ≤ o.ptr
  bufferTape : o.base+131072 ≤ o.start ∨ o.start+o.tape.size ≤ o.base
  bufferLast : o.last ≠ 0 → o.base+131072 ≤ o.last ∨ o.last+o.lastBytes ≤ o.base
  tapeLast : o.last ≠ 0 → o.start+o.tape.size ≤ o.last ∨ o.last+o.lastBytes ≤ o.start

structure Output.Stored (o : Output) (m : RAM) : Prop where
  base : readLE m 8 o.ptr = o.base
  size : readLE m 4 (o.ptr+12) = o.size
  start : readLE m 8 (o.ptr+16) = o.start
  visit : readLE m 8 (o.ptr+160) = o.visit
  arg : readLE m 8 (o.ptr+168) = o.arg
  last : readLE m 8 (o.ptr+176) = o.last
  bytes : ∀ i, i < o.tape.size → (m (o.start + i)).toNat = Zstd.byteAt o.tape i

structure Output.At (o : Output) (m : RAM) (pos : Nat) : Prop where
  position : readLE m 4 (o.ptr+8) = pos
  current : pos%2048 ≠ 0 → readLE m 8 (o.ptr+152) = o.page (pos/2048)
  owned : pos%2048 ≠ 0 → readLE m 2 (o.owner (pos/2048)) = pos/2048

theorem Output.slot_lt (o : Output) (i : Nat) : o.slot i < 64 := by
  unfold slot RVSlot.optimized
  split
  · assumption
  exact Nat.lt_succ_of_le Nat.and_le_right

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
