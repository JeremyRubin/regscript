import BatchSelector

/-! Run rs_take on the unread argument suffix. An in-bounds
literal produces a span in the caller's scratch area. Truncation
leaves both the output and the cursor unchanged. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def subspan (v : Registers) (p len n : Nat) (bs : List UInt8) (m : RAM) :=
  Take.after m (v 11) (base v+48) p (len-bs.length) n bs.length

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d p len fuel take n : Nat} {m : RAM} {bs : List UInt8}

theorem subspan_outside (v : Registers) (p len n : Nat) (bs : List UInt8) (m : RAM) (i : Nat)
    (cursor : i < v 11+16 ∨ v 11+24 ≤ i) (scratch : i < base v+48 ∨ base v+64 ≤ i) :
    subspan v p len n bs m i = m i :=
  Take.outside _ _ _ _ _ _ _ _ cursor (.inr scratch)

theorem Operands.span (input : Operands domain v d p len m bs)
    (top : base v+176 = v 2) (ok : n ≤ bs.length) :
    let a := subspan v p len n bs m
    Operands domain v d p len a (bs.drop n) ∧
    readLE a 8 (base v+48) = RVReader.borrowed p (len-bs.length) ∧
    readLE a 8 (base v+56) = n := by
  have := input.reader.remaining
  have := input.sep.reader
  have := input.sep.program
  have fits : len-bs.length + bs.length < 2^64 := by have := input.reader.fits; omega
  have cursor := Take.cursor m (v 11) (base v+48) p fits ok
  refine ⟨{ input with reader := ?_ }, Take.span _ _ fits ok (by omega) (by omega)⟩
  exact input.reader.after_read (dst := base v+48) (stop := base v+64) ok (by omega) (by omega)
    cursor (subspan_outside _ _ _ _ _ _)

theorem Literal.invoke (layout : Literal (loadLinked text 0) l take) (w : Registers) :
    runSegment (loadLinked text 0) rv 4 (l.start+73) w =
      .tail (address take) (put (spanArgs rv w) 1 (address (l.start+77))) := by
  rw [layout.setup, Replay.direct_call layout.target]

theorem Literal.borrow (layout : Literal (loadLinked text 0) l take)
    (leaf : Link.Leaf text take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (l.start+73) w m) (state : Active domain v pc d w m)
    (input : Operands domain v d p len m bs) (length : w 11 = n) :
    let a := subspan v p len n bs m
    ∃ u, Active domain v pc d u a ∧ u 22 = w 22 ∧ u 26 = w 26 ∧
      u 10 = (if n ≤ bs.length then 1 else 0) ∧
      Link.AtPC text domain s (fuel+22) (l.start+77) u a := by
  let t := put (spanArgs rv w) 1 (address (l.start+77))
  have top := state.frame.top
  rw [state.sp] at top
  have := state.frame.room
  have := input.sep.reader
  have := input.reader.remaining
  have rd : t 10 = v 11 := by
    change rv.plus (w 8) 0 = _
    rw [state.reader]
    exact Nat.mod_eq_of_lt (by have := input.reader.room; omega)
  have dst : t 12 = base v+48 := by
    change rv.plus (w 2) 48 = _
    rw [state.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have total : len-bs.length + bs.length = len := Nat.sub_add_cancel input.reader.remaining
  obtain ⟨cpu, steps, entry, mapped⟩ := hit.then_tail leaf.toImage (by decide) (layout.invoke w)
  have run := verifier_take (r := t) leaf entry mapped (pc := l.start+77) rfl
    (by rw [rd]; exact input.reader.room) (by omega)
    (show len-bs.length+bs.length < 2^64 by rw [total]; exact input.reader.fits)
    (by omega) (by rw [rd]; exact input.header) (data := p)
    (by rw [rd]; exact input.reader.data) (by rw [rd, total]; exact input.reader.size)
    (by rw [rd]; exact input.reader.pos)
  rw [rd, dst, show t 11 = n from length] at run
  obtain ⟨u, abi, status, cpu', reads, done⟩ := run
  have fixed : Fixed w t :=
    (((Fixed.refl w).put 12 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide)
  have kept : Fixed t u := fun i quiet _ => abi i quiet
  refine ⟨u, (state.move (fixed.trans kept)).store ?_, abi 22 rfl, abi 26 rfl, status,
    cpu', steps.append reads, done⟩
  intro i inside
  exact subspan_outside _ _ _ _ _ _ _ (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
