import RegScript.RV.Match.First
import RegScript.RV.Match.Replay
import RegScript.RV.Match.Visit
import RegScript.RV.Match.Preserve

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (Initial post)
open ZstdMatch (pieceLength piece_bounds)

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

private theorem callback_memory {m : RAM} {out pos n size visitor ctx current : Nat}
    (cursor : readLE m 4 (out+8) = pos) (enabled : readLE m 8 (out+160) = visitor)
    (stored : readLE m 4 (out+12) = size) (context : readLE m 8 (out+168) = ctx)
    (buffer : readLE m 8 (out+152) = current) :
    let events := advanceEvents out pos n size visitor ++ visitorEvents out ctx current
    consistent events m ∧ applyStores events m = storeLE m 4 (out+8) (pos+n) := by
  have same (width p : Nat) (away : out+12 ≤ p) :
      readLE (storeLE m 4 (out+8) (pos+n)) width p = readLE m width p :=
    read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)
  have count := (same 4 (out+12) (by omega)).trans stored
  have page := (same 8 (out+152) (by omega)).trans buffer
  have arg := (same 8 (out+168) (by omega)).trans context
  dsimp only [advanceEvents, visitorEvents]
  split
  · exact ⟨⟨cursor, enabled, count, page, arg, trivial⟩, rfl⟩
  · exact ⟨⟨cursor, enabled, page, arg, trivial⟩, rfl⟩

/-- Drive the inlined advance up to the transfer to a due visitor.
Both visitor arguments loaded from memory survive the cursor store. -/
theorem callback {s : Registers} {m : RAM} {out pos n size visitor ctx current fuel : Nat}
    (output : s 18 = out) (piece : s 8 = n) (enough : 18 ≤ fuel)
    (record : out+184 ≤ 2^64) (target : ReturnAddress code.length visitor)
    (cursor : readLE m 4 (out+8) = pos) (enabled : readLE m 8 (out+160) = visitor)
    (stored : readLE m 4 (out+12) = size) (context : readLE m 8 (out+168) = ctx)
    (buffer : readLE m 8 (out+152) = current)
    (within : pos+n ≤ size) (cap : size ≤ 4000000) (visit : Visit visitor (pos+n) size) :
    let final := (execute rv code fuel 194 s).drive m
    VisitRequest s visitor ctx current pos n final.1 ∧
      final.2 = storeLE m 4 (out+8) (pos+n) := by
  have arg : ctx < 2^64 := context ▸ read_fits m 8 (out+168)
  have page : current < 2^64 := buffer ▸ read_fits m 8 (out+152)
  have trace := advance_visit (k := fuel-18) (by omega) target arg page
    within cap output piece visit
  rw [show fuel-18+18 = fuel by omega] at trace
  have memory := callback_memory (n := n) cursor enabled stored context buffer
  have result := reaches_drive trace memory.1
  exact ⟨result.1, result.2.trans memory.2⟩

/-- Read the span using the visitor's actual ABI argument registers.
A visit exposes exactly one full page or the final short page. -/
def VisitorBytes (m bytes : RAM) (base size : Nat) : Trace → Prop
  | .tail _ args =>
    args 13 = min 2048 (size - args 11) ∧
    base ≤ args 12 ∧ args 12 + args 13 ≤ base + min size 131072 ∧
    (List.range (args 13)).map (fun i => m (args 12+i)) =
      (List.range (args 13)).map (fun i => bytes (args 11+i))
  | _ => False

theorem visitor_bytes {s : Registers} {tr : Trace} {m initial bytes : RAM}
    {tape : ByteArray} {base pos n size visitor ctx : Nat}
    (request : VisitRequest s visitor ctx
      (base + pageSlot wordRead tape (pos/2048)*2048) pos n tr)
    (nonempty : 0 < n) (inside : pos%2048+n ≤ 2048)
    (within : pos+n ≤ size) (visit : Visit visitor (pos+n) size)
    (replay : ∀ i < min size 131072, m (base+i) =
      Physical.replay (pageSlot wordRead tape) initial bytes (pos+n) i) :
    VisitorBytes m bytes base size tr := by
  cases tr <;> try contradiction
  obtain ⟨_, _, _, start, page, len, _⟩ := request
  rw [VisitorBytes, start, page, len]
  have hi := in_buffer tape within inside
  unfold Physical.address at hi
  obtain ⟨count, content⟩ :=
    Physical.advance (pageSlot wordRead tape) initial bytes nonempty inside within visit.2
  refine ⟨count, Nat.le_add_right _ _, by omega, Eq.trans ?_ content⟩
  apply List.map_congr_left
  intro i mem
  have := List.mem_range.mp mem
  rw [Nat.add_assoc, replay _ (by omega)]

/-- Run the linked entry through every external copy in the first
fragment to a page or end-of-output callback. The visitor sees the
updated cursor and the physical replay prefix. No return is assumed. -/
theorem drive_callback (r : Registers) {out base f start pos dist last : Nat}
    {visitor ctx : Nat} {body physical h} {mem initial bytes : RAM}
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
    (live : available (pageSlot wordRead (schedule h)) pos dist)
    (stackAway : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ f ∨
      f+112 ≤ last+2*((pos-dist)/2048))
    (enabled : readLE mem 8 (out+160) = visitor)
    (stored : readLE mem 4 (out+12) = h.size) (context : readLE mem 8 (out+168) = ctx)
    (target : ReturnAddress code.length visitor)
    (visit : Visit visitor (pos+pieceLength pos dist (r 12)) h.size) :
    let run := (linked emitPagedMatchBytes 120 r).drive mem
    let dst := RVDestination.address (schedule h) base pos
    let slot := pageSlot wordRead (schedule h)
    let n := pieceLength pos dist (r 12)
    Copies base (min h.size 131072) 20 (fun tr m =>
      let final := tr.drive m
      (∃ s, VisitRequest s visitor ctx (base+slot (pos/2048)*2048) pos n final.1 ∧
        CopyFrame r f out (r 12) s ∧ s 8 = n ∧ s 9 = dist) ∧
      VisitorBytes final.2 (ZstdCopy.copy bytes pos dist n) base h.size final.1 ∧
      readLE final.2 4 (out+8) = pos+n ∧
      (∀ i < min h.size 131072, final.2 (base+i) =
        Physical.replay slot initial (ZstdCopy.copy bytes pos dist n) (pos+n) i) ∧
      ∃ after, post (applyStores (saves r f) mem) after (schedule h) out base pos ∧
        final.2 = storeLE (Physical.filled (markUse after last pos dist)
          bytes pos dist dst n) 4 (out+8) (pos+n)) 12 run.1 run.2 := by
  obtain ⟨request, _, _, history, after, updated, effect⟩ :=
    drive_first r ok enough positive window valid record room backing table space stack
      fits arg offset matchLen output data separate apart frameAway outAway lastAway
      init pointer buffer live
  refine copy_live_piece (k := 4) positive valid matchLen enough room live request history ?_
  dsimp only
  intro fuel t ge frame lenEq offEq upper replay
  rw [effect] at replay ⊢
  have lo : base ≤ RVDestination.address (schedule h) base pos := Nat.le_add_right _ _
  obtain ⟨cursor, ptr, _, current, argPtr, count⟩ := preserved (bytes := bytes) init updated
    lo upper output frameAway outAway apart stackAway
  have cap := (prefix_bounds ok).2.1
  have bounds := piece_bounds (p := pos) (d := dist) (Nat.pos_of_ne_zero matchLen)
  have within : pos+pieceLength pos dist (r 12) ≤ h.size := by omega
  obtain ⟨called, stores⟩ := callback frame.output lenEq ge record target cursor
    (ptr.trans enabled) (count.trans stored) (argPtr.trans context) current within cap visit
  refine ⟨⟨t, called, frame, lenEq, offEq⟩,
    visitor_bytes (initial := initial) called bounds.1 bounds.2.2.1 within visit ?_,
    ?_, ?_, after, updated, stores⟩
  · intro i hi
    rw [stores, store_outside _ _ _ _ _ (by omega)]
    exact replay i hi
  · rw [stores]
    exact read_store _ _ _ _ (by omega)
  · intro i hi
    rw [stores, store_outside _ _ _ _ _ (by omega)]
    exact replay i hi

end RegScript.RVPagedMatch
