import RegScript.Nano.FourH.Alphabet

namespace RegScript.NanoBase.Auth.Stream
open FourHWire (Code Read)
open FourH (Token Distance)

def slot (raw : Fin (8*bytes) → Fin frame) (table : Array (Nat × Nat)) (idx : Nat) : Reader frame Nat :=
  match table[idx]? with
  | none => reject
  | some (base,width) => bindR (field raw width) fun v => unit (base+v)

theorem slot_eq (bs : ByteArray) (f : Frame frame) (raw : Fin (8*bs.size) → Fin frame)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val) (table : Array (Nat × Nat)) (idx : Nat)
    (small : ∀ i : Fin table.size, table[i].2 ≤ 25) :
    Correct bs f (slot raw table idx) (FourHWire.readSlot table idx) := by
  cases h : table[idx]? with
  | none =>
    simp only [slot,FourHWire.readSlot,h]
    exact reject_eq bs f
  | some bw =>
    obtain ⟨b,w⟩ := bw
    have hi : idx < table.size := by
      by_cases hi : idx < table.size
      · exact hi
      · rw [Array.getElem?_eq_none (by omega)] at h
        contradiction
    have e := small ⟨idx,hi⟩
    have e' : table[idx] = (b,w) := by simpa [hi] using h
    change table[idx].2 ≤ 25 at e
    rw [e'] at e
    rw [slot,FourHWire.readSlot,h]
    exact bind_eq (field_eq bs f raw input w e) (fun v => unit_eq bs f (b+v))

/-- Decode one token directly from the two live tables and the raw
extra bits. Recent-distance tokens skip the distance codebook. -/
def token (raw : Fin (8*bytes) → Fin frame) (lit dist : Reader frame Nat) : Reader frame (Token Distance) :=
  bindR lit fun s =>
    if s < 256 then unit (.literal (UInt8.ofNat s))
    else bindR (slot raw FourHWire.lengths ((s-256)%36)) fun len =>
      match (s-256)/36 with
      | 0 => bindR dist fun ds => bindR (slot raw FourHWire.distances ds) fun d => unit (.copy len (.new d))
      | 1 => unit (.copy len .first)
      | 2 => unit (.copy len .second)
      | 3 => unit (.copy len .third)
      | _ => reject

theorem token_eq (bs : ByteArray) (f : Frame frame) (raw : Fin (8*bs.size) → Fin frame)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val) (lit dist : Reader frame Nat)
    (lc dc : Code) (ls : Correct bs f lit (FourHWire.symbol lc)) (ds : Correct bs f dist (FourHWire.symbol dc)) :
    Correct bs f (token raw lit dist) (FourHWire.token lc dc) := by
  have lenBits : ∀ i : Fin FourHWire.lengths.size, FourHWire.lengths[i].2 ≤ 25 := by decide +kernel
  have distBits : ∀ i : Fin FourHWire.distances.size, FourHWire.distances[i].2 ≤ 25 := by decide +kernel
  unfold token FourHWire.token
  apply bind_eq ls
  intro s
  by_cases isLit : s < 256
  · simp only [if_pos isLit]; apply unit_eq
  · simp only [if_neg isLit]
    apply bind_eq (slot_eq bs f raw input _ _ lenBits)
    intro len
    generalize (s-256)/36 = kind
    cases kind with
    | zero =>
      apply bind_eq ds
      intro idx
      exact bind_eq (slot_eq bs f raw input _ idx distBits) (fun d => unit_eq bs f (Token.copy len (Distance.new d)))
    | succ k =>
      cases k with
      | zero => apply unit_eq
      | succ k =>
        cases k with
        | zero => apply unit_eq
        | succ k => cases k <;> first | apply unit_eq | apply reject_eq

end RegScript.NanoBase.Auth.Stream
