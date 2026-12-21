import RegScript.RV.Match.Transfer
import RegScript.RV.Match.Host
import RegScript.RV.Match.Access
import RegScript.RV.Match.Range

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (Initial post)
open ZstdMatch (pieceLength piece_bounds)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

/-- A call to memcpy must use disjoint, in-bounds ranges. Its source
bytes have to equal the logical history even if another page has just
reused a slot. -/
def CopySafe (mem bytes : RAM) (base capacity dst src pos dist width : Nat) :=
  0 < width ∧ base ≤ dst ∧ dst + width ≤ base + capacity ∧
    base ≤ src ∧ src + width ≤ base + capacity ∧
    (src + width ≤ dst ∨ dst + width ≤ src) ∧
    ∀ i < width, mem (src+i) = bytes (pos-dist+i)

private theorem safe {r : Registers} {out base f pos dist last size len : Nat}
    {mem after initial bytes : RAM} {tape : ByteArray}
    (positive : dist ≠ 0) (valid : dist ≤ pos) (matchLen : len ≠ 0)
    (enough : pos+len ≤ size) (live : available (pageSlot wordRead tape) pos dist)
    {t : Trace}
    (request : CopyRequest r f out len (RVDestination.address tape base pos)
      (RVDestination.address tape base (pos-dist)) dist (pieceLength pos dist len) t)
    (updated : post (applyStores (saves r f) mem) after tape out base pos)
    (stack : f+112 ≤ base ∨ base+min size 131072 ≤ f)
    (record : out+184 ≤ base ∨ base+min size 131072 ≤ out)
    (table : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ base ∨
      base+min size 131072 ≤ last+2*((pos-dist)/2048))
    (buffer : ∀ i < min size 131072, mem (base+i) =
      Physical.replay (pageSlot wordRead tape) initial bytes pos i) :
    let width := copyWidth dist (pieceLength pos dist len)
    CopySafe (markUse after last pos dist) bytes base (min size 131072)
      (RVDestination.address tape base pos) (RVDestination.address tape base (pos-dist))
      pos dist width ∧
    HostCopy t (markUse after last pos dist) base (min size 131072) pos dist width
      (pageSlot wordRead tape) initial bytes ∧
    ∀ i < min size 131072, markUse after last pos dist (base+i) =
      Physical.replay (pageSlot wordRead tape) initial bytes pos i := by
  intro width
  have someBytes := Nat.pos_of_ne_zero matchLen
  have ⟨nonzero, fits⟩ := copyWidth_bound (Nat.pos_of_ne_zero positive)
    (piece_bounds (p := pos) (d := dist) someBytes).1
  have ⟨lo, hi, start, stop, apart⟩ := seed_ranges tape base valid someBytes enough live fits
  have saved (p : Nat) (lower : base ≤ p) (upper : p < base+min size 131072) :
      markUse after last pos dist p = mem p := by
    have same : after p = mem p :=
      (updated.outside p (by omega)).trans (saves_outside _ _ _ _ (by omega))
    unfold markUse
    split
    · exact same
    · rename_i enabled
      have := table enabled
      exact (store_outside _ _ _ _ _ (by omega)).trans same
  have history (i : Nat) (inside : i < min size 131072) :
      markUse after last pos dist (base+i) =
        Physical.replay (pageSlot wordRead tape) initial bytes pos i :=
    (saved (base+i) (by omega) (by omega)).trans (buffer i inside)
  have reads (i : Nat) (inside : i < width) :
      markUse after last pos dist (RVDestination.address tape base (pos-dist)+i) =
        bytes (pos-dist+i) := by
    change i < copyWidth dist (pieceLength pos dist len) at inside
    unfold RVDestination.address at stop ⊢
    rw [Nat.add_assoc, history _ (by omega)]
    exact Physical.seed _ _ _ valid live (Nat.lt_of_lt_of_le inside fits)
  have bounds := piece_bounds (p := pos) (d := dist) someBytes
  exact ⟨⟨nonzero, lo, hi, start, stop, apart, reads⟩,
    host_copy request (by omega) hi history reads, history⟩

/-- Drive the linked image to its first external call from byte RAM.
The host receives the prescribed physical addresses, valid ranges and
the source bytes of the logical history. Only the frame, destination
installation and optional last-use store can have changed RAM. -/
theorem drive_first (r : Registers) {out base f start pos dist last : Nat}
    {body physical h} {mem initial bytes : RAM}
    (ok : admit body physical = some h) (enough : pos+r 12 ≤ h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (record : out+184 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (table : last + 2*((pos-dist)/2048) + 2 ≤ 2^64)
    (space : f+112 < 2^64) (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (arg : r 10 = out) (offset : r 11 = dist) (matchLen : r 12 ≠ 0)
    (output : f+112 ≤ out ∨ out+184 ≤ f) (data : f+112 ≤ start ∨ start+h.tape.length ≤ f)
    (separate : out+184 ≤ start ∨ start+h.tape.length ≤ out)
    (apart : last ≠ 0 → last + 2*((pos-dist)/2048) + 2 ≤ out ∨
      out+184 ≤ last + 2*((pos-dist)/2048))
    (frameAway : f+112 ≤ base ∨ base+min h.size 131072 ≤ f)
    (outAway : out+184 ≤ base ∨ base+min h.size 131072 ≤ out)
    (lastAway : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ base ∨
      base+min h.size 131072 ≤ last+2*((pos-dist)/2048))
    (init : Initial mem (schedule h) out base start pos) (pointer : readLE mem 8 (out+176) = last)
    (buffer : ∀ i < min h.size 131072, mem (base+i) =
      Physical.replay (pageSlot wordRead (schedule h)) initial bytes pos i)
    (live : available (pageSlot wordRead (schedule h)) pos dist) :
    let run := (linked emitPagedMatchBytes 120 r).drive mem
    let dst := RVDestination.address (schedule h) base pos
    let src := RVDestination.address (schedule h) base (pos-dist)
    let n := pieceLength pos dist (r 12)
    let saved := applyStores (saves r f) mem
    CopyRequest r f out (r 12) dst src dist n run.1 ∧
      CopySafe run.2 bytes base (min h.size 131072) dst src pos dist (copyWidth dist n) ∧
      HostCopy run.1 run.2 base (min h.size 131072) pos dist (copyWidth dist n)
        (pageSlot wordRead (schedule h)) initial bytes ∧
      (∀ i < min h.size 131072, run.2 (base+i) =
        Physical.replay (pageSlot wordRead (schedule h)) initial bytes pos i) ∧
      ∃ after, post saved after (schedule h) out base pos ∧ run.2 = markUse after last pos dist := by
  have present : pos < h.size := by omega
  obtain ⟨updated, events⟩ :=
    lookup_memory r dist ok present room (f := f) (by omega) data (by omega) init
  obtain ⟨validReads, stores⟩ := events (fragmentEvents out base last pos dist)
  obtain ⟨reads, marked⟩ := fragment_memory output apart init pointer updated
  have trace := transfer_first r ok present positive window valid record room backing table
    space stack fits arg offset matchLen updated.2.2 live
  obtain ⟨request, effect⟩ := reaches_drive trace (validReads.mpr reads)
  have final := effect.trans (stores.trans marked)
  obtain ⟨ranges, copied, history⟩ := safe positive valid matchLen enough live request updated
    frameAway outAway lastAway buffer
  exact ⟨request, final.symm ▸ ranges, final.symm ▸ copied, final.symm ▸ history, _, updated, final⟩

end RegScript.RVPagedMatch
