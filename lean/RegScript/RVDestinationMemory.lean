import RegScript.RVDestination
import RegScript.RVRam

namespace RegScript.RVDestination
open RV64 RVSlot Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

/-- Unused slots may hold arbitrary bits. A source in the written
prefix necessarily maps to a slot that has already had an owner. -/
def Owners (mem : RAM) (out : Nat) (slot : Nat → Nat) (pages : Nat) : Prop :=
  ∀ s i, s < 64 → owner slot s pages = some i → readLE mem 2 (ownerPtr out s) = i

theorem Owners.empty (mem : RAM) (out : Nat) (slot : Nat → Nat) :
    Owners mem out slot 0 := by
  intro _ _ _ h
  contradiction

private theorem occupied (slot : Nat → Nat) {src pages : Nat} (installed : src < pages) :
    ∃ i, owner slot (slot src) pages = some i := by
  induction pages with
  | zero => omega
  | succ n ih =>
    rw [owner]
    split
    · exact ⟨_, rfl⟩
    · rename_i diff
      exact ih (by have : n ≠ src := fun h => diff (congrArg slot h); omega)

/-- Test the actual two-byte owner field for the next match. The count
of installed pages includes the destination even on its first byte. -/
theorem check_owner {mem : RAM} {out pos : Nat} {tape : ByteArray} (distance : Nat)
    (table : Owners mem out (pageSlot wordRead tape) (pos/2048+1)) :
    let src := (pos-distance)/2048
    readLE mem 2 (ownerPtr out (pageSlot wordRead tape src)) = src ↔
      available (pageSlot wordRead tape) pos distance := by
  intro src
  obtain ⟨i, holds⟩ := occupied (pageSlot wordRead tape)
    (by unfold src; omega : src < pos/2048+1)
  rw [available_iff_owner, holds, table _ i (pageSlot_bound tape src) holds]
  simp [src]

private theorem slot_reads {mem : RAM} {tape : ByteArray} {out start i : Nat}
    (pointer : readLE mem 8 (out+16) = start)
    (backed : ∀ j < tape.size, (mem (start+j)).toNat = byteAt tape j)
    (room : offset i + width i ≤ tape.size) (rest : List Event) :
    consistent (RVSlot.events tape out start i ++ rest) mem = consistent rest mem ∧
    applyStores (RVSlot.events tape out start i ++ rest) mem = applyStores rest mem := by
  have one (j : Nat) (h : j < tape.size) : readLE mem 1 (start+j) = byteAt tape j := by
    simp [readLE, backed _ h]
  rw [RVSlot.events, access_eq]
  by_cases direct : i < 64
  · simp [direct]
  unfold width at room
  rw [if_neg direct] at room ⊢
  have lo := one (offset i) (by split at room <;> omega)
  by_cases narrow : shift i < 3
  · simp [narrow, consistent, applyStores, pointer, lo]
  · rw [if_neg narrow] at room
    have hi := one (offset i+1) (by omega)
    rw [← Nat.add_assoc] at hi
    simp [narrow, consistent, applyStores, pointer, lo, hi]

def update (mem : RAM) (out base i s : Nat) :=
  storeLE (storeLE mem 2 (ownerPtr out s) i) 8 (out+152) (base+s*2048)

private theorem preserved (mem : RAM) (p v q a n : Nat) (sep : a+n ≤ p ∨ p+q ≤ a) :
    readLE (storeLE mem q p v) n a = readLE mem n a :=
  read_same _ _ fun j lo hi => store_outside _ _ _ _ _ (by omega)

private theorem install_owner {mem : RAM} {out base i : Nat} {slot : Nat → Nat}
    (old : Owners mem out slot i) (small : i < 65536) :
    Owners (update mem out base i (slot i)) out slot (i+1) := by
  intro s j bound holds
  rw [owner] at holds
  rw [update, preserved _ _ _ _ _ _ (by unfold ownerPtr; omega)]
  split at holds
  · rename_i atSlot
    rw [atSlot, read_store _ _ _ _ small]
    exact Option.some.inj holds
  · rw [preserved _ _ _ _ _ _ (by unfold ownerPtr; omega)]
    exact old s j bound holds

/-- The current pointer may be stale at a boundary. The incoming
owner table represents only the pages already started. -/
structure Initial (mem : RAM) (tape : ByteArray) (out base start pos : Nat) : Prop where
  position : readLE mem 4 (out+8) = pos
  buffer : readLE mem 8 out = base
  pointer : readLE mem 8 (out+16) = start
  bytes : ∀ j < tape.size, (mem (start+j)).toNat = byteAt tape j
  current : pos%2048 ≠ 0 →
    readLE mem 8 (out+152) = base + pageSlot wordRead tape (pos/2048)*2048
  table : Owners mem out (pageSlot wordRead tape) ((pos+2047)/2048)

def post (mem after : RAM) (tape : ByteArray) (out base pos : Nat) : Prop :=
  let i := pos/2048
  let slot := pageSlot wordRead tape
  after = (if pos%2048 = 0 then update mem out base i (slot i) else mem) ∧
    readLE after 8 (out+152) = base+slot i*2048 ∧ Owners after out slot (i+1)

theorem memory {mem : RAM} {tape : ByteArray} {out base start pos : Nat}
    (init : Initial mem tape out base start pos)
    (small : pos < 4000000) (fits : address tape base pos < 2^64)
    (room : offset (pos/2048) + width (pos/2048) ≤ tape.size) :
    consistent (events tape out base start pos) mem ∧
      post mem (applyStores (events tape out base start pos) mem) tape out base pos := by
  have table := init.table
  simp only [events, consistent, init.position, true_and, applyStores, post]
  by_cases edge : pos%2048 = 0
  · rw [show (pos+2047)/2048 = pos/2048 by omega] at table
    simp only [if_pos edge]
    obtain ⟨reads, writes⟩ := slot_reads init.pointer init.bytes room
      (installed out base (pos/2048) (pageSlot wordRead tape (pos/2048)))
    rw [reads, writes]
    simp only [installed, consistent, applyStores, init.buffer, true_and]
    rw [address, Physical.address, edge, Nat.add_zero] at fits
    exact ⟨rfl, read_store _ _ _ _ fits, install_owner table (by omega)⟩
  · rw [show (pos+2047)/2048 = pos/2048+1 by omega] at table
    simp only [if_neg edge, consistent, applyStores, init.current edge, table, and_self]

/-- Run the actual leaf from initial RAM. The result is the address
in the physical replay model. Only the current pointer and the new
owner can change, and the owner table is ready for check_owner. -/
theorem drive_destination (regs : Registers) {body physical h out base start pos} {mem : RAM}
    (ok : admit body physical = some h) (present : pos < h.size)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (init : Initial mem (schedule h) out base start pos) :
    ∃ after, (call destinationBytes 32 out (regs 11) regs).drive mem =
      (.ret (address (schedule h) base pos), after) ∧
      post mem after (schedule h) out base pos := by
  have bound : pos/2048*Native.page < h.size := by unfold Native.page; omega
  have size : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  have trace := call_destination regs ok present record room backing
  obtain ⟨reads, writes⟩ := memory init (Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1)
    (address_bound present room) (by rw [size]; exact read_bounds ok bound)
  exact ⟨_, matches_drive trace reads, writes⟩

theorem post.outside {mem after : RAM} {tape : ByteArray} {out base pos : Nat}
    (finished : post mem after tape out base pos) (p : Nat)
    (away : p < out+24 ∨ out+160 ≤ p) : after p = mem p := by
  rw [finished.1]
  split
  · have bound := pageSlot_bound tape (pos/2048)
    rw [update, store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by unfold ownerPtr; omega)]
  · rfl

/-- Both the standalone and inlined source selectors see the original
tape after any destination stores. -/
theorem source_memory {body physical h out base start pos i} {mem after : RAM}
    (ok : admit body physical = some h) (present : i * Native.page < h.size)
    (separate : out+160 ≤ start ∨ start+h.tape.length ≤ out)
    (init : Initial mem (schedule h) out base start pos)
    (finished : post mem after (schedule h) out base pos) :
    consistent (RVSlot.events (schedule h) out start i) after ∧
      applyStores (RVSlot.events (schedule h) out start i) after = after := by
  have size : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  have pointer : readLE after 8 (out+16) = start :=
    (read_same _ _ (fun j _ hi => finished.outside j (by omega))).trans init.pointer
  have bytes (j : Nat) (bound : j < (schedule h).size) :
      (after (start+j)).toNat = byteAt (schedule h) j := by
    rw [finished.outside _ (by omega)]
    exact init.bytes j bound
  have room := read_bounds ok present
  rw [← size] at room
  simpa only [List.append_nil, consistent, applyStores, iff_true, eq_iff_iff] using
    slot_reads pointer bytes room []

/-- A match looks up the source only after destination has installed
the new owner. The standalone slot reader runs on the post-call RAM.
Its result selects exactly the owner field deciding availability. -/
theorem drive_source (regs : Registers) {body physical h out base start pos}
    {mem after : RAM} (distance : Nat)
    (ok : admit body physical = some h) (present : pos < h.size)
    (record : out+160 ≤ 2^64) (backing : start+h.tape.length ≤ 2^64)
    (separate : out+160 ≤ start ∨ start+h.tape.length ≤ out)
    (init : Initial mem (schedule h) out base start pos)
    (finished : post mem after (schedule h) out base pos) :
    let src := (pos-distance)/2048
    let slot := pageSlot wordRead (schedule h)
    (call slotBytes 20 out src regs).drive after = (.ret (slot src), after) ∧
      (readLE after 2 (ownerPtr out (slot src)) = src ↔ available slot pos distance) := by
  intro src slot
  have source : src * Native.page < h.size := by unfold src Native.page; omega
  obtain ⟨_, trace⟩ := call_admitted regs ok source (by omega : out+24 ≤ 2^64) backing
  obtain ⟨reads, stores⟩ := source_memory ok source separate init finished
  exact ⟨(matches_drive trace reads).trans (congrArg (Prod.mk _) stores),
    check_owner distance finished.2.2⟩

end RegScript.RVDestination
