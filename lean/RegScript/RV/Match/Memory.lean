import RegScript.RV.Match.Reject
import RegScript.RV.Match.Frame

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (ownerPtr Initial post)

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem saved_initial (r : Registers) {f out base start pos : Nat}
    {mem : RAM} {tape : ByteArray}
    (output : f+112 ≤ out ∨ out+160 ≤ f) (data : f+112 ≤ start ∨ start+tape.size ≤ f)
    (init : Initial mem tape out base start pos) :
    Initial (applyStores (saves r f) mem) tape out base start pos := by
  have field (n p : Nat) (lo : out ≤ p) (hi : p+n ≤ out+160) :
      readLE (applyStores (saves r f) mem) n p = readLE mem n p :=
    read_same _ _ fun j a b => saves_outside _ _ _ _ (by omega)
  refine ⟨(field _ _ (by omega) (by omega)).trans init.position,
    (field _ _ (by omega) (by omega)).trans init.buffer,
    (field _ _ (by omega) (by omega)).trans init.pointer, ?_, ?_, ?_⟩
  · intro j bound
    rw [saves_outside _ _ _ _ (by omega)]
    exact init.bytes j bound
  · exact fun mid => (field _ _ (by omega) (by omega)).trans (init.current mid)
  · intro s i bound held
    exact (field _ _ (by unfold ownerPtr; omega) (by unfold ownerPtr; omega)).trans
      (init.table s i bound held)

theorem lookup_memory (r : Registers) {out base f start pos : Nat} (dist : Nat)
    {body physical h} {mem : RAM}
    (ok : admit body physical = some h) (present : pos < h.size)
    (room : base+min h.size 131072 ≤ 2^64)
    (output : f+112 ≤ out ∨ out+160 ≤ f) (data : f+112 ≤ start ∨ start+h.tape.length ≤ f)
    (separate : out+160 ≤ start ∨ start+h.tape.length ≤ out)
    (init : Initial mem (schedule h) out base start pos) :
    let saved := applyStores (saves r f) mem
    let after := applyStores (RVDestination.events (schedule h) out base start pos) saved
    post saved after (schedule h) out base pos ∧
      ∀ rest, let transcript := checkedEvents r f out base start pos dist (schedule h) after rest
              (consistent transcript mem ↔ consistent rest after) ∧
              applyStores transcript mem = applyStores rest after := by
  intro saved after
  have size : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  have initial := saved_initial r output (by rw [size]; exact data) init
  have dst : pos/2048*Native.page < h.size := by unfold Native.page; omega
  obtain ⟨reads, writes⟩ := RVDestination.memory initial
    (Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1)
    (RVDestination.address_bound present room) (by rw [size]; exact read_bounds ok dst)
  have src : (pos-dist)/2048*Native.page < h.size := by unfold Native.page; omega
  obtain ⟨lookup, same⟩ := RVDestination.source_memory ok src separate initial writes
  refine ⟨writes, ?_⟩
  intro rest transcript
  simp only [transcript, checkedEvents, lookupEvents, consistent_append, consistent,
    saves_consistent, initial.position, reads, lookup, true_and, same,
    stores_append, applyStores]
  exact ⟨⟨And.right, fun h => ⟨rfl, h⟩⟩, rfl⟩

/-- Start with an arbitrary stack and a disjoint output record and tape.
Both owner reads and stack reloads come from the RAM left by the actual
stores. A rejected match can still install the incoming destination. -/
theorem drive_stale (r : Registers) (k : Nat) {out base f start pos dist : Nat}
    {body physical h} {mem : RAM}
    (ok : admit body physical = some h) (present : pos < h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (addr : ReturnAddress code.length (r 1)) (space : f+112 < 2^64)
    (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (arg : r 10 = out) (offset : r 11 = dist) (matchLen : r 12 ≠ 0)
    (output : f+112 ≤ out ∨ out+160 ≤ f) (data : f+112 ≤ start ∨ start+h.tape.length ≤ f)
    (separate : out+160 ≤ start ∨ start+h.tape.length ≤ out)
    (init : Initial mem (schedule h) out base start pos)
    (stale : ¬available (pageSlot wordRead (schedule h)) pos dist) :
    let run := (linked emitPagedMatchBytes (k+100) r).drive mem
    Returned r 0 run.1 ∧ post (applyStores (saves r f) mem) run.2 (schedule h) out base pos := by
  obtain ⟨updated, events⟩ :=
    lookup_memory r dist ok present room output data separate init
  obtain ⟨consistentIff, result⟩ := events (loads r f)
  have reads := consistentIff.mpr (loads_consistent (mem := mem) fits fun p lo hi =>
    updated.outside p (by omega))
  rw [applyStores_loads] at result
  have trace := call_stale r k ok present positive window valid record room backing
    addr space stack fits arg offset matchLen updated.2.2 stale
  obtain ⟨ret, stores⟩ := reaches_drive trace reads
  exact ⟨ret, (stores.trans result).symm ▸ updated⟩

end RegScript.RVPagedMatch
