import RegScript.RV.Match.Preserve

namespace RegScript.RVPagedMatch
open RV64 Zstd
open RVDestination (Initial post ownerPtr)

/-- Neither the optional last-use store nor a copy into the output buffer
writes into a disjoint region. -/
theorem unchanged_region {after bytes : RAM}
    {base cap dst pos dist last n addr len : Nat}
    (lo : base ≤ dst) (hi : dst+n ≤ base+cap)
    (away : addr+len ≤ base ∨ base+cap ≤ addr)
    (separate : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ addr ∨
      addr+len ≤ last+2*((pos-dist)/2048))
    (p : Nat) (lower : addr ≤ p) (upper : p < addr+len) :
    Physical.filled (markUse after last pos dist) bytes pos dist dst n p = after p := by
  rw [Physical.filled, if_neg (by omega), markUse]
  split
  · rfl
  · rename_i active
    have := separate active
    exact store_outside _ _ _ _ _ (by omega)

/-- A nonempty fragment leaves exactly one more installed page than
the number of complete pages preceding its start. At a boundary the
next destination lookup will replace the current pointer. -/
private theorem next_initial {out base start pos n : Nat} {mem after m : RAM} {tape : ByteArray}
    (init : Initial mem tape out base start pos) (updated : post mem after tape out base pos)
    (record : ∀ p, out ≤ p → p < out+184 → m p = after p)
    (schedule : ∀ p, start ≤ p → p < start+tape.size → m p = after p)
    (separate : out+184 ≤ start ∨ start+tape.size ≤ out)
    (nonempty : 0 < n) (inside : pos%2048+n ≤ 2048) (small : pos+n ≤ 4000000) :
    Initial (storeLE m 4 (out+8) (pos+n)) tape out base start (pos+n) := by
  let next := storeLE m 4 (out+8) (pos+n)
  have saved (p : Nat) (low : out ≤ p) (high : p < out+184)
      (away : p < out+8 ∨ out+12 ≤ p) : next p = after p :=
    (store_outside m 4 (out+8) (pos+n) p (by omega)).trans (record p low high)
  have prior (p : Nat) (range : out ≤ p ∧ p < out+8 ∨ out+16 ≤ p ∧ p < out+24) :
      next p = mem p :=
    (saved p (by omega) (by omega) (by omega)).trans (updated.outside p (by omega))
  refine ⟨read_store _ _ _ _ (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · exact (read_same _ _ fun p _ _ => prior p (by omega)).trans init.buffer
  · exact (read_same _ _ fun p _ _ => prior p (by omega)).trans init.pointer
  · intro j hj
    rw [store_outside _ _ _ _ _ (by omega), schedule _ (by omega) (by omega),
      updated.outside _ (by omega), init.bytes j hj]
  · intro interior
    rw [show (pos+n)/2048 = pos/2048 by omega]
    exact (read_same _ _ fun p _ _ => saved p (by omega) (by omega) (by omega)).trans updated.2.1
  · rw [show (pos+n+2047)/2048 = pos/2048+1 by omega]
    intro s i bound owns
    refine Eq.trans (read_same _ _ ?_) (updated.2.2 s i bound owns)
    intro p lower upper
    unfold ownerPtr at lower upper
    exact saved p (by omega) (by omega) (by omega)

/-- The loop reuses the same stack frame for every fragment. The copied
bytes preserve that frame and the position read by advance. Updating
the position reestablishes the destination and schedule invariants. -/
theorem continued {f out base cap dst start pos dist last n : Nat}
    {mem after bytes : RAM} {tape : ByteArray}
    (init : Initial mem tape out base start pos)
    (updated : post mem after tape out base pos)
    (lo : base ≤ dst) (hi : dst+n ≤ base+cap)
    (output : f+112 ≤ out ∨ out+184 ≤ f)
    (frameAway : f+112 ≤ base ∨ base+cap ≤ f)
    (outAway : out+184 ≤ base ∨ base+cap ≤ out)
    (apart : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ out ∨ out+184 ≤ last+2*((pos-dist)/2048))
    (stackAway : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ f ∨ f+112 ≤ last+2*((pos-dist)/2048))
    (separate : out+184 ≤ start ∨ start+tape.size ≤ out)
    (tapeAway : start+tape.size ≤ base ∨ base+cap ≤ start)
    (markAway : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ start ∨
      start+tape.size ≤ last+2*((pos-dist)/2048))
    (nonempty : 0 < n) (inside : pos%2048+n ≤ 2048) (small : pos+n ≤ 4000000) :
    let m := Physical.filled (markUse after last pos dist) bytes pos dist dst n
    let next := storeLE m 4 (out+8) (pos+n)
    readLE m 4 (out+8) = pos ∧
      readLE m 8 (out+160) = readLE mem 8 (out+160) ∧
      (∀ p, f ≤ p → p < f+112 → m p = mem p) ∧
      Initial next tape out base start (pos+n) ∧
      readLE next 8 (out+160) = readLE mem 8 (out+160) ∧
      readLE next 8 (out+176) = readLE mem 8 (out+176) := by
  intro m next
  have record : ∀ p, out ≤ p → p < out+184 → m p = after p :=
    unchanged_region lo hi outAway apart
  have schedule : ∀ p, start ≤ p → p < start+tape.size → m p = after p :=
    unchanged_region lo hi tapeAway markAway
  have stack : ∀ p, f ≤ p → p < f+112 → m p = after p :=
    unchanged_region lo hi frameAway stackAway
  have same (p : Nat) (range : out ≤ p ∧ p < out+24 ∨ out+160 ≤ p ∧ p < out+184) :
      m p = mem p :=
    (record p (by omega) (by omega)).trans (updated.outside p (by omega))
  have fields (p : Nat) (low : out+160 ≤ p) (high : p < out+184) : next p = mem p :=
    (store_outside m 4 (out+8) (pos+n) p (by omega)).trans (same p (.inr ⟨low, high⟩))
  refine ⟨?_, ?_, ?_, next_initial init updated record schedule separate nonempty inside small,
    ?_, ?_⟩
  · exact (read_same _ _ fun p _ _ => same p (by omega)).trans init.position
  · exact read_same _ _ fun p _ _ => same p (by omega)
  · intro p lower upper
    exact (stack p lower upper).trans (updated.outside p (by omega))
  · exact read_same _ _ fun p _ _ => fields p (by omega) (by omega)
  · exact read_same _ _ fun p _ _ => fields p (by omega) (by omega)

end RegScript.RVPagedMatch
