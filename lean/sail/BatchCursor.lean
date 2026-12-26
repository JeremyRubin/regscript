import BatchSelector

/-! The scan calls rs_cursor with a null age output. A successful
binding writes a single bank index and returns before the age load. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def bankArgs (op : Alu) (w : Registers) (d n : Nat) :=
  let t := put (put w 10 d) 12 (op.signed 32 n)
  put (put t 13 (op.plus (w 2) 44)) 14 (op.plus (w 21) 0)

def boundRegs (op : Alu) (w : Registers) (count : Nat) :=
  let t := put w 15 (op.plus (w 10) 0)
  put (put t 10 (op.signed 32 count)) 10 (op.leftWord (op.signed 32 count) 1)

def slotRegs (op : Alu) (w : Registers) :=
  let t := put w 10 (op.plus (w 11) (2^64-1))
  let t := put t 16 (op.shift (t 10) 1)
  put t 10 (op.plus (w 15) (t 16))

structure Cursor (code : List Insn) (l : Site) (c : Nat) : Prop where
  setup : ∀ op w, runSegment code op 6 (l.start+54) w =
    .read 8 (op.plus (w 9) 344) fun d =>
    .read 4 (op.plus (w 2) 64) fun n =>
      runSegment code op 2 (l.start+58) (bankArgs op w d n)
  target : Replay.callTarget code (l.start+58) = some (address c)
  nonzero : ∀ w, runSegment code rv 1 c w =
    if w 11 = 0 then .tail (address (c+39)) w else .tail (address (c+1)) w
  bound : ∀ op w, runSegment code op 4 (c+1) w =
    .read 4 (op.plus (w 10) 1552) fun count =>
      let t := boundRegs op w count
      if t 10 < w 11 then .tail (address (c+39)) t else .tail (address (c+5)) t
  bind : ∀ op w, runSegment code op 7 (c+5) w =
    let t := slotRegs op w
    .read 1 (op.plus (t 10) 1592) fun bank =>
      let u := put (put t 17 bank) 10 (op.plus 0 1)
      .write 4 (op.plus (w 13) 0) (op.low bank)
        (if w 14 = 0 then .tail (address (c+40)) u else .tail (address (c+12)) u)
  success : ∀ w, runSegment code rv 1 (c+40) w =
    dispatch code.length (jalrTarget (w 1) 0) w (runSegment code rv 0)
  failure : ∀ w, runSegment code rv 2 (c+39) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 0) (runSegment code rv 0)
  room : address (l.start+60) < 2^64
  status : ∀ w, runSegment code rv 1 (l.start+60) w =
    if w 10 = 0 then .tail (address l.reject) w else .tail (address (l.start+61)) w
  mode : ∀ w, runSegment code rv 1 (l.start+61) w =
    if w 19 ≠ 0 then .tail (address (l.start+39)) w else .tail (address (l.start+62)) w

structure Bindings (domain : Nat → Prop) (v : Registers) (d count : Nat) (m : RAM) : Prop where
  pool : Field domain v 8 (v 10+344)
  pointer : readLE m 8 (v 10+344) = d
  size : Field domain v 4 (d+1552)
  countVal : readLE m 4 (d+1552) = count
  small : count ≤ 255
  slot : ∀ i, i < count → Field domain v 1 (d + i + 1592)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d c count fuel n source : Nat} {m a : RAM}

theorem Bindings.keep (h : Bindings domain v d count m)
    (same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) :
    Bindings domain v d count a :=
  { h with
    pointer := (h.pool.read same).trans h.pointer
    countVal := (h.size.read same).trans h.countVal }

theorem Cursor.call (code : Cursor (loadLinked text 0) l c) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+54) w m)
    (state : Active domain v pc d w m) (stack : Mapped domain 176 (base v))
    (fields : Bindings domain v d count m) (arg : readLE m 4 (base v+64) = n) :
    let t := put (bankArgs rv w d n) 1 (address (l.start+60))
    Active domain v pc d t m ∧ t 13 = base v+44 ∧ t 14 = rv.plus (w 21) 0 ∧
      Link.AtPC text domain s (fuel+6) c t m := by
  intro t
  have top := state.frame.top
  rw [state.sp] at top
  have := state.frame.room
  have fixed : Fixed w t :=
    (((((Fixed.refl w).put 10 _ (by decide)).put 12 _ (by decide)).put 13 _ (by decide)).put
      14 _ (by decide)).put 1 _ (by decide)
  refine ⟨state.move fixed, ?_, ?_, ?_⟩
  · change rv.plus (w 2) 44 = _
    rw [state.sp]
    exact Nat.mod_eq_of_lt (by omega)
  · rfl
  · apply hit.then_segment image (k := 6) (by decide)
    have := fields.pool.fits
    rw [code.setup, state.machine, state.sp,
      show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 64 = base v+64 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load fields.pool.mapped fields.pointer ?_
    refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) arg ?_
    rw [Replay.direct_call code.target]
    exact Link.Reaches.tail _ _ _ _

private theorem twice (small : count ≤ 255) :
    rv.leftWord (rv.signed 32 count) 1 = 2*count :=
  (show ∀ n : Fin 256, rv.leftWord (rv.signed 32 n.val) 1 = 2*n.val by
    decide +kernel) ⟨count, by omega⟩

theorem Cursor.check (code : Cursor (loadLinked text 0) l c) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel c w m)
    (state : Active domain v pc d w m) (fields : Bindings domain v d count m)
    (pool : w 10 = d) (selector : w 11 = rv.signed 32 source) (nz : source ≠ 0) :
    let t := boundRegs rv w count
    Active domain v pc d t m ∧ t 15 = d ∧ Link.AtPC text domain s (fuel+5)
      (if source ≤ 2*count then c+5 else c+39) t m := by
  intro t
  have fixed : Fixed w t :=
    (((Fixed.refl w).put 15 _ (by decide)).put 10 _ (by decide)).put 10 _ (by decide)
  have := fields.size.fits
  refine ⟨state.move fixed, ?_, ?_⟩
  · change rv.plus (w 10) 0 = d
    rw [pool]
    exact Nat.mod_eq_of_lt (by omega)
  have nonzero : w 11 ≠ 0 := by
    rw [selector]
    change sx 32 source ≠ 0
    unfold sx
    split <;> omega
  have test := code.nonzero w
  rw [if_neg nonzero] at test
  have next := hit.then_tail image (by decide) test
  apply next.then_segment image (k := 4) (by decide)
  rw [code.bound, pool, show rv.plus d 1552 = d+1552 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load fields.size.mapped fields.countVal ?_
  dsimp only
  have limit : t 10 = 2*count := twice fields.small
  have ok : t 10 < w 11 ↔ ¬ source ≤ 2*count := by
    have := fields.small
    rw [limit, selector]
    change 2*count < sx 32 source ↔ _
    unfold sx
    split <;> omega
  by_cases valid : source ≤ 2*count
  · rw [if_neg (mt ok.mp (fun h => h valid)), if_pos valid]
    exact Link.Reaches.tail _ _ _ _
  · rw [if_pos (ok.mpr valid), if_neg valid]
    exact Link.Reaches.tail _ _ _ _

def bankWrite (v : Registers) (d source : Nat) (m : RAM) :=
  storeLE m 4 (base v+44) (readLE m 1 (d + (source-1)/2 + 1592))

private theorem offset (nz : source ≠ 0) (small : source ≤ 510) :
    rv.shift (rv.plus (rv.signed 32 source) (2^64-1)) 1 = (source-1)/2 := by
  change srlw (add (sx 32 source) (2^64-1)) 1 = _
  unfold srlw add sx
  rw [Nat.shiftRight_eq_div_pow, show 2^(1%32) = (2 : Nat) from rfl, if_pos (by omega : source < 2^(32-1))]
  split <;> omega

theorem Cursor.write (code : Cursor (loadLinked text 0) l c) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (c+5) w m)
    (state : Active domain v pc d w m) (fields : Bindings domain v d count m)
    (pool : w 15 = d) (selector : w 11 = rv.signed 32 source) (nz : source ≠ 0)
    (valid : source ≤ 2*count) (dst : w 13 = base v+44) (skip : w 14 = 0) :
    let a := bankWrite v d source m
    ∃ u, Active domain v pc d u a ∧ u 1 = w 1 ∧ u 22 = w 22 ∧ u 26 = w 26 ∧
      u 10 = 1 ∧ Link.AtPC text domain s (fuel+7) (c+40) u a := by
  let slot := (source-1)/2
  let bank := readLE m 1 (d + slot + 1592)
  let t := slotRegs rv w
  let u := put (put t 17 bank) 10 1
  have fixed : Fixed w u :=
    (((((Fixed.refl w).put 10 _ (by decide)).put 16 _ (by decide)).put 10 _ (by decide)).put
      17 _ (by decide)).put 10 _ (by decide)
  have field := fields.slot slot (by unfold slot; omega)
  have := field.fits
  have := fields.small
  have top := state.frame.top
  rw [state.sp] at top
  have := state.frame.room
  have addr : t 10 = d + slot := by
    have eq (op : Alu) : slotRegs op w 10 =
        op.plus (w 15) (op.shift (op.plus (w 11) (2^64-1)) 1) := rfl
    unfold t
    rw [eq, pool, selector, offset nz (by omega)]
    exact Nat.mod_eq_of_lt (by change d + slot < 2^64; omega)
  have byte : rv.low bank = bank := Nat.mod_eq_of_lt
    (Nat.lt_trans (read_fits m 1 (d + slot + 1592)) (by decide : 256^1 < 2^32))
  refine ⟨u, (state.move fixed).store ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro i inside
    exact store_outside _ _ _ _ _ (by omega)
  · apply hit.then_segment image (k := 7) (by decide)
    rw [code.bind]
    dsimp only
    unfold t at addr
    rw [addr, dst,
      show rv.plus (d+slot) 1592 = d+slot+1592 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v+44) 0 = base v+44 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load field.mapped (show readLE m 1 (d+slot+1592) = bank from rfl) ?_
    rw [if_pos skip]
    refine Link.Reaches.store byte ?_
    exact Link.Reaches.tail _ _ u _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
