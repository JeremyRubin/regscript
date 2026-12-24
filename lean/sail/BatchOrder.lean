import BatchRecord

/-! Scan-mode definition order. A call in a definition targets an
earlier body or produces the structural success marker. Outside a
definition the routine body pointer is never loaded. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def ordered (op : Alu) (w : Registers) (body data : Nat) :=
  let t := put (put w 11 body) 12 data
  let t := put t 13 (op.ltU body data)
  put (put t 10 (op.xor (t 13) 1)) 20 (op.join (t 13) (w 20))

structure Order (code : List Insn) (l : Site) : Prop where
  flag : ∀ op w, runSegment code op 2 (l.start+97) w =
    .read 1 (op.plus (w 8) 468) fun f =>
      if f = 0 then .tail (address (l.start+107)) (put w 10 f)
      else .tail (address (l.start+99)) (put w 10 f)
  compare : ∀ op w, runSegment code op 6 (l.start+99) w =
    .read 8 (op.plus (w 26) 0) fun body =>
    .read 8 (op.plus (w 8) 0) fun data =>
      let t := ordered op w body data
      if w 19 ≠ 0 then .tail (address (l.start+110)) t else .tail (address (l.start+105)) t
  main : ∀ w, runSegment code rv 1 (l.start+107) w =
    if w 19 = 0 then .tail (address (l.start+136)) w else .tail (address (l.start+108)) w
  more : ∀ op w, runSegment code op 2 (l.start+108) w =
    .tail (address (l.start+110)) (put (put w 10 (op.plus 0 0)) 20 (op.plus 0 1))
  again : ∀ op w, runSegment code op 3 (l.start+110) w =
    .read 8 (op.plus (w 2) 16) fun single =>
      let t := put (put w 11 single) 11 (op.join (w 10) single)
      if t 11 = 0 then .tail (address l.start) t else .tail (address (l.start+113)) t
  result : ∀ op w, runSegment code op 2 (l.start+113) w =
    .tail (address (l.reject+1)) (put w 18 (op.plus (w 10) 1))

structure Definition (domain : Nat → Prop) (v : Registers) (m : RAM) (ptr : Nat) : Prop where
  flag : Field domain v 1 (v 11+468)
  body : inDefinition v m ≠ 0 → Field domain v 8 ptr

def marker (v : Registers) (m : RAM) (ptr p : Nat) : Bool :=
  decide (inDefinition v m ≠ 0 ∧ p ≤ readLE m 8 ptr)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d p ptr len fuel : Nat} {m a : RAM} {bs : List UInt8}

theorem Definition.keep (h : Definition domain v m ptr) (p : Nat)
    (same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) :
    Definition domain v a ptr ∧ marker v a ptr p = marker v m ptr p := by
  have flag : inDefinition v a = inDefinition v m := h.flag.read same
  refine ⟨⟨h.flag, fun live => h.body (flag ▸ live)⟩, ?_⟩
  unfold marker
  rw [flag]
  by_cases main : inDefinition v m = 0
  · simp [main]
  rw [(h.body main).read same]

private theorem flags (w : Registers) (body p : Nat) :
    let t := ordered rv w body p
    t 10 = (decide (p ≤ body)).toNat ∧ (body < p → t 20 &&& 1 = 1) := by
  have eq (op : Alu) :
      let t := ordered op w body p
      t 10 = op.xor (op.ltU body p) 1 ∧ t 20 = op.join (op.ltU body p) (w 20) := ⟨rfl, rfl⟩
  obtain ⟨status, more⟩ := eq rv
  dsimp only
  rw [status, more]
  change (sltu body p ^^^ 1) = _ ∧ (body < p → (sltu body p ||| w 20) &&& 1 = 1)
  by_cases earlier : body < p
  · simp [sltu, earlier, Nat.not_le.mpr earlier]
  · simp [sltu, earlier, Nat.le_of_not_lt earlier]

theorem Order.readFlag (layout : Order (loadLinked text 0) l) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+97) w m)
    (state : Active domain v pc d w m) (field : Field domain v 1 (v 11+468)) :
    Link.AtPC text domain s (fuel+2) (if inDefinition v m = 0 then l.start+107 else l.start+99)
      (put w 10 (inDefinition v m)) m := by
  apply hit.then_segment image (k := 2) (by decide)
  have := field.fits
  rw [layout.flag, state.reader,
    show rv.plus (v 11) 468 = v 11+468 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load field.mapped (show readLE m 1 (v 11+468) = inDefinition v m from rfl) ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Order.check (layout : Order (loadLinked text 0) l) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+97) w m)
    (state : Active domain v pc d w m) (whereAt : w 26 = ptr) (scan : v 13 = 1)
    (input : Operands domain v d p len m bs) (fields : Definition domain v m ptr) :
    let stop := marker v m ptr p
    ∃ u, Active domain v pc d u m ∧ u 10 = stop.toNat ∧
      (stop = false → u 20 &&& 1 = 1) ∧
      Link.AtPC text domain s (fuel+8) (l.start+110) u m := by
  let t := put w 10 (inDefinition v m)
  have ready : Active domain v pc d t m := state.move ((Fixed.refl w).put 10 _ (by decide))
  have mode : t 19 ≠ 0 := by rw [ready.scan, scan]; decide
  have next := layout.readFlag image hit state fields.flag
  by_cases main : inDefinition v m = 0
  · rw [if_pos main] at next
    have branch := layout.main t
    rw [if_neg mode] at branch
    have start := next.then_tail image (by decide) branch
    have done := start.then_tail image (by decide) (layout.more rv t)
    have fixed : Fixed t (put (put t 10 (rv.plus 0 0)) 20 (rv.plus 0 1)) :=
      ((Fixed.refl t).put 10 _ (by decide)).put 20 _ (by decide)
    refine ⟨_, ready.move fixed, ?_, fun _ => by change (1 : Nat) &&& 1 = 1; decide, ?_⟩
    · simp only [marker, main, ne_eq, not_true_eq_false, false_and, decide_false]
      rfl
    · rw [show fuel+8 = 3+(fuel+2+1+2) by omega]
      exact done.weaken 3
  rw [if_neg main] at next
  let body := readLE m 8 ptr
  let u := ordered rv t body p
  have fixed : Fixed t u :=
    (((((Fixed.refl t).put 11 _ (by decide)).put 12 _ (by decide)).put 13 _ (by decide)).put
      10 _ (by decide)).put 20 _ (by decide)
  have eq : marker v m ptr p = decide (p ≤ body) := by simp [marker, main, body]
  obtain ⟨status, more⟩ := flags t body p
  refine ⟨u, ready.move fixed, by rw [eq]; exact status, ?_, ?_⟩
  · intro earlier
    rw [eq] at earlier
    exact more (by simpa using earlier)
  · apply next.then_segment image (k := 6) (by decide)
    have field := fields.body main
    have := field.fits
    have := input.reader.room
    have location : t 26 = ptr := whereAt
    rw [layout.compare rv t, location, ready.reader,
      show rv.plus ptr 0 = ptr from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load field.mapped (show readLE m 8 ptr = body from rfl) ?_
    refine Link.Reaches.load (fun i lo hi => input.header i lo (by omega)) input.reader.data ?_
    dsimp only
    rw [if_pos mode]
    exact Link.Reaches.tail _ _ _ _

/-- Only an unmarked BATCH continues to another ID. A single call
returns COMPLETE. A marker returns SUCCESS_MARKER for either form. -/
def Scanned (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v : Registers) (pc d fuel : Nat) (m : RAM) (stop : Bool) : Prop :=
  if v 12 = 0x5d ∧ stop = false then
    ∃ u, Active domain v pc d u m ∧ u 20 &&& 1 = 1 ∧
      Link.AtPC text domain s (fuel+3) l.start u m
  else
    ∃ u, Preserved v u ∧ u 10 = stop.toNat+1 ∧ Link.AtPC text domain s (fuel+21) pc u m

theorem Order.exit (layout : Order (loadLinked text 0) l) (image : Link.Image text)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (hit : Link.AtPC text domain s fuel (l.start+113) w m)
    (state : Active domain v pc d w m) {stop : Bool} (status : w 10 = stop.toNat) :
    ∃ u, Preserved v u ∧ u 10 = stop.toNat+1 ∧ Link.AtPC text domain s (fuel+18) pc u m := by
  let t := put w 18 (rv.plus (w 10) 1)
  have next := hit.then_tail image (by decide) (layout.result rv w)
  have last := next.then_tail image (by decide) (ids.stop t)
  have kept := ((Fixed.refl w).put 18 (rv.plus (w 10) 1) (by decide)).put
    10 (rv.plus (t 18) 0) (by decide)
  obtain ⟨u, abi, code, done⟩ := finish image pop (state.frame.move kept)
    (fun _ _ _ _ => rfl) last
  refine ⟨u, abi, code.trans ?_, done⟩
  change rv.plus (rv.plus (w 10) 1) 0 = _
  rw [status]
  cases stop <;> decide

theorem Order.route (layout : Order (loadLinked text 0) l) (image : Link.Image text)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (hit : Link.AtPC text domain s fuel (l.start+110) w m)
    (state : Active domain v pc d w m) (stack : Mapped domain 176 (base v))
    {stop : Bool} (status : w 10 = stop.toNat) (more : stop = false → w 20 &&& 1 = 1) :
    Scanned text domain s l v pc d fuel m stop := by
  let single := if v 12 = 0x5d then 0 else 1
  let t := put (put w 11 single) 11 (rv.join (w 10) single)
  have live : Active domain v pc d t m :=
    state.move (((Fixed.refl w).put 11 _ (by decide)).put 11 _ (by decide))
  have repeatId : t 11 = 0 ↔ v 12 = 0x5d ∧ stop = false := by
    change rv.join (w 10) single = 0 ↔ _
    rw [status]
    unfold single
    by_cases batch : v 12 = 0x5d
    · rw [if_pos batch]
      simp only [batch, true_and]
      cases stop <;> decide
    · rw [if_neg batch]
      simp only [batch, false_and]
      cases stop <;> decide
  have next : Link.AtPC text domain s (fuel+3)
      (if t 11 = 0 then l.start else l.start+113) t m := by
    apply hit.then_segment image (k := 3) (by decide)
    have top := state.frame.top
    rw [state.sp] at top
    have := state.frame.room
    rw [layout.again, state.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) state.single ?_
    change Link.Reaches domain (if t 11 = 0 then .tail (address l.start) t
      else .tail (address (l.start+113)) t) m _
    split <;> exact Link.Reaches.tail _ _ _ _
  unfold Scanned
  split
  · rename_i again
    rw [if_pos (repeatId.mpr again)] at next
    exact ⟨t, live, more again.2, next⟩
  · rename_i last
    rw [if_neg (mt repeatId.mp last)] at next
    exact layout.exit image ids pop next live status

open ReleaseBatch in
theorem FromEntry.scanRecord (run : FromEntry text l)
    (layout : Scan (loadLinked text 0) l) (order : Order (loadLinked text 0) l)
    {reader take : Nat} (code : ArgumentCode text l reader take)
    {memory arities tail rest : Bytes} {r : CSource.Reader} {more : Bool}
    {id n : UInt8} {table cursors : Nat} {args : List Arg}
    (entry : Ready s v (SailProof.ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) (sep : Separate v d p r.len)
    (arg : Input domain (fromCaller v d) m memory r p arities.length more)
    (scan : v 13 = 1) (wire : r.unread memory = id :: tail)
    (ordinary : (more && id == 255) = false) (arity : arities[id.toNat]? = some n)
    (bindings : Bindings domain v d cursors m)
    (fields : Arity domain v m d table id n)
    (definition : Definition domain v m (table + 32 * id.toNat))
    (valid : readArgs cursors n.toNat tail = some (args, rest)) :
    record arities cursors (r.unread memory) =
      some (⟨id.toNat, args⟩, rest) ∧
    ∃ b, Operands domain v d p r.len b rest ∧
      Scanned text domain s l v pc d (guardSteps v+73+151*n.toNat+8) b
        (Batch.marker v m (table + 32 * id.toNat) p) ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → b i = m i := by
  obtain ⟨parsed, t, b, live, whereAt, suffix, hit, same⟩ :=
    run.arguments layout code entry ram h sep arg scan wire ordinary arity bindings fields valid
  obtain ⟨check, eq⟩ := definition.keep p same
  obtain ⟨u, state, status, next, branch⟩ :=
    order.check code.span.toImage hit live whereAt scan suffix check
  refine ⟨parsed, b, suffix, ?_, same⟩
  rw [← eq]
  exact order.route code.span.toImage code.ids code.pop branch state h.stack status next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
