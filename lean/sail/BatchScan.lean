import BatchParser

/-! In scan mode neither execution debit nor RESTORE bookkeeping
runs. The next two loads select the routine pointer and its arity. -/
namespace RegScript.RV64.SailProof.Batch

open CSource BatchId

noncomputable section

def descriptor (a : Alu) (v : Registers) (p : Nat) :=
  let offset := a.left (v 10) 5
  put (put (put v 26 p) 10 offset) 26 (a.plus p offset)

structure Scan (code : List Insn) (l : Site) : Prop where
  index : ∀ a v, runSegment code a 4 (l.start+14) v =
    .read 8 (a.plus (v 24) 1576) fun p =>
      let t := descriptor a v p
      if v 27 = 0 then .tail (address (l.start+29)) t else .tail (address (l.start+18)) t
  bypass : ∀ a v, runSegment code a 1 (l.start+29) v =
    if v 25 ≠ 0 then .tail (address (l.start+34)) v else .tail (address (l.start+30)) v
  arity : ∀ a v, runSegment code a 2 (l.start+34) v =
    .read 1 (a.plus (v 26) 26) fun n =>
      if n = 0 then .tail (address (l.start+97)) (put v 10 n)
      else .tail (address (l.start+36)) (put v 10 n)
  beginArgs : ∀ a v, runSegment code a 2 (l.start+36) v =
    .tail (address (l.start+42)) (put v 22 (a.plus 0 0))

/-- A field read after dispatch must be outside both write regions. -/
structure Field (domain : Nat → Prop) (v : Registers) (n p : Nat) : Prop where
  fits : p+n ≤ 2^64
  mapped : Mapped domain n p
  stack : p+n ≤ base v ∨ v 2 ≤ p
  cursor : p+n ≤ v 11+16 ∨ v 11+24 ≤ p

structure Arity (domain : Nat → Prop) (v : Registers) (m : RAM)
    (d table : Nat) (id n : UInt8) : Prop where
  pointer : Field domain v 8 (d+1576)
  tablePtr : readLE m 8 (d+1576) = table
  field : Field domain v 1 (table + 32 * id.toNat+26)
  value : readLE m 1 (table + 32 * id.toNat+26) = n.toNat

variable {domain : Nat → Prop} {v w : Registers} {a m : RAM}
  {text : List Nat} {s : Cpu} {l : Site} {d table : Nat} {id n : UInt8}

theorem Field.read {k p : Nat} (h : Field domain v k p)
    (same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) :
    readLE a k p = readLE m k p :=
  read_same _ _ fun i lo hi =>
    same i (by have := h.stack; omega) (by have := h.cursor; omega)

variable {pc fuel : Nat}

/-- The arity branch is shared by the scan, BATCH debit, regular
call and RESTORE paths. Fuel is measured at the arity load. -/
def Arguments (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v : Registers) (pc d fuel : Nat) (a : RAM) (ptr : Nat) (n : UInt8) : Prop :=
  ∃ u, Active domain v pc d u a ∧ u 26 = ptr ∧ u 10 = n.toNat ∧
    if n.toNat = 0 then Link.AtPC text domain s (fuel+2) (l.start+97) u a
    else u 22 = 0 ∧ Link.AtPC text domain s (fuel+4) (l.start+42) u a

theorem Scan.lookup (layout : Scan (loadLinked text 0) l) (image : Link.Image text)
    (start : Link.AtPC text domain s fuel (l.start+14) w a)
    (chosen : w 10 = id.toNat) (state : Active domain v pc d w a)
    (pointer : Field domain v 8 (d+1576)) (tablePtr : readLE a 8 (d+1576) = table)
    (bound : table + 32 * id.toNat < 2^64) :
    ∃ t, Active domain v pc d t a ∧ t 26 = table + 32 * id.toNat ∧
      Link.AtPC text domain s (fuel+4) (if t 27 = 0 then l.start+29 else l.start+18) t a := by
  let t := descriptor rv w table
  have keep : Fixed w t :=
    (((Fixed.refl w).put 26 table (by decide)).put 10 _ (by decide)).put 26 _ (by decide)
  refine ⟨t, state.move keep, ?_, ?_⟩
  · change rv.plus table (rv.left (w 10) 5) = _
    rw [chosen, show rv.left id.toNat 5 = 32 * id.toNat from
      (show ∀ x : Fin 256, rv.left x.val 5 = 32*x.val by decide +kernel) id.toFin]
    exact Nat.mod_eq_of_lt bound
  · apply start.then_segment image (k := 4) (by decide)
    have := pointer.fits
    rw [layout.index, state.pool, keep 27 rfl (by decide),
      show rv.plus d 1576 = d+1576 from Nat.mod_eq_of_lt (by omega)]
    constructor
    · rw [Link.Backed]
      exact ⟨pointer.mapped, by dsimp only; split <;> trivial⟩
    · rw [Trace.drive, tablePtr]
      dsimp only
      split <;> rfl

theorem Scan.readArity {ptr : Nat}
    (layout : Scan (loadLinked text 0) l) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+34) w a)
    (state : Active domain v pc d w a) (whereAt : w 26 = ptr)
    (field : Field domain v 1 (ptr+26)) (value : readLE a 1 (ptr+26) = n.toNat) :
    Arguments text domain s l v pc d fuel a ptr n := by
  let u := put w 10 n.toNat
  have keep : Fixed w u := (Fixed.refl w).put 10 _ (by decide)
  have next : Link.AtPC text domain s (fuel+2)
      (if n.toNat = 0 then l.start+97 else l.start+36) u a := by
    apply hit.then_segment image (k := 2) (by decide)
    have := field.fits
    rw [layout.arity, whereAt, show rv.plus ptr 26 = ptr+26 from Nat.mod_eq_of_lt (by omega)]
    constructor
    · rw [Link.Backed]
      exact ⟨field.mapped, by split <;> trivial⟩
    · rw [Trace.drive, value]
      split <;> rfl
  by_cases zero : n.toNat = 0
  · rw [if_pos zero] at next
    exact ⟨u, state.move keep, whereAt, rfl, by rw [if_pos zero]; exact next⟩
  rw [if_neg zero] at next
  have first := next.then_tail image (by decide) (layout.beginArgs rv u)
  exact ⟨put u 22 0, state.move (keep.put 22 _ (by decide)), whereAt, rfl,
    by rw [if_neg zero]; exact ⟨rfl, first⟩⟩

theorem FromEntry.index (run : FromEntry text l) (image : Link.Image text)
    (layout : Scan (loadLinked text 0) l)
    {memory arities tail : ReleaseBatch.Bytes} {r : Reader} {pc p : Nat} {more : Bool}
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) (sep : Separate v d p r.len)
    (arg : Input domain (fromCaller v d) m memory r p arities.length more)
    (wire : r.unread memory = id :: tail)
    (ordinary : (more && id == 255) = false) (arity : arities[id.toNat]? = some n)
    (fields : Arity domain v m d table id n) :
    (∀ cursors, ReleaseBatch.record arities cursors (r.unread memory) = do
      let (args, rest) ← ReleaseBatch.readArgs cursors n.toNat tail
      return (⟨id.toNat, args⟩, rest)) ∧
    ∃ after, (∃ t, Active domain v pc d t after ∧ t 26 = table + 32 * id.toNat ∧
      Link.AtPC text domain s (guardSteps v+68)
        (if t 27 = 0 then l.start+29 else l.start+18) t after) ∧
      readLE after 8 (v 11+16) = r.pos+1 ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → after i = m i := by
  obtain ⟨after, done, pos, same⟩ := run entry ram h sep arg
  have bound := (List.getElem?_eq_some_iff.mp arity).choose
  have choice : onWire more arities.length (r.unread memory) = .routine id := by
    simp [wire, onWire, decideId, ordinary, bound]
  rw [choice] at done
  obtain ⟨_, w, chosen, state, _, start⟩ := done
  refine ⟨fun _ => by simp [wire, ReleaseBatch.record, arity], after,
    layout.lookup image start chosen state fields.pointer
      ((fields.pointer.read same).trans fields.tablePtr) (by have := fields.field.fits; omega),
    ?_, same⟩
  rw [pos, wire]
  simp

/-- The arity stored in the descriptor selected by the machine is
the same one that the release parser passes to readArgs. -/
theorem FromEntry.scan (run : FromEntry text l) (image : Link.Image text)
    (layout : Scan (loadLinked text 0) l)
    {memory arities tail : ReleaseBatch.Bytes} {r : Reader} {pc p : Nat} {more : Bool}
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) (sep : Separate v d p r.len)
    (arg : Input domain (fromCaller v d) m memory r p arities.length more)
    (scan : v 13 = 1) (wire : r.unread memory = id :: tail)
    (ordinary : (more && id == 255) = false) (arity : arities[id.toNat]? = some n)
    (fields : Arity domain v m d table id n) :
    (∀ cursors, ReleaseBatch.record arities cursors (r.unread memory) = do
      let (args, rest) ← ReleaseBatch.readArgs cursors n.toNat tail
      return (⟨id.toNat, args⟩, rest)) ∧
    ∃ after, Arguments text domain s l v pc d (guardSteps v+69) after (table + 32 * id.toNat) n ∧
      readLE after 8 (v 11+16) = r.pos+1 ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → after i = m i := by
  obtain ⟨record, after, ⟨t, live, location, indexed⟩, pos, same⟩ :=
    run.index image layout entry ram h sep arg wire ordinary arity fields
  obtain ⟨free, skip, _⟩ := live.scanning scan
  rw [if_pos free] at indexed
  have bypass : runSegment (loadLinked text 0) rv 1 (l.start+29) t =
      .tail (address (l.start+34)) t := by rw [layout.bypass, if_pos skip]
  exact ⟨record, after, layout.readArity image (indexed.then_tail image (by decide) bypass)
    live location fields.field ((fields.field.read same).trans fields.value), pos, same⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
