import ExecSegmentPluralSlot

/-! The payload can have a separate length table, fixed width,
  or an inline little-endian length. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

def Found (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start : Nat) (a : RAM) (i n pool lengths : Nat) (b : ReleaseDirectory.Bank)
    (first f j p size : Nat) :=
  ∃ fuel t, Cursor domain v t pc a i n pool lengths b first f j ∧ t 5 = p ∧ t 6 = size ∧
    Link.AtPC text domain s fuel (start+106) t a

private theorem PluralCode.external (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+102) w a)
    (c : Cursor domain v w pc a i n pool lengths b first f j)
    (idx : w 6 = k) (ptr : w 5 = p) (small : k < 520000)
    (room : lengths+2*k+2 ≤ 2^64) (mapped : Mapped domain 2 (lengths+2*k))
    (size : readLE a 2 (lengths+2*k) = xs.length) :
    Found text domain s v pc start a i n pool lengths b first f j p xs.length := by
  have offset : rv.right (rv.left k 32) 31 = 2*k := by
    simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have current : Cursor domain v (tableRegs rv w xs.length) pc a i n pool lengths b first f j := by
    unfold tableRegs
    iterate 4 refine Cursor.temp ?_ _ _ (by decide)
    exact c
  refine ⟨fuel+4, _, current, ptr, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.table, c.table, idx, offset,
    show rv.plus lengths (2*k) = lengths+2*k from Nat.mod_eq_of_lt (by omega),
    show rv.plus (lengths+2*k) 0 = lengths+2*k from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load mapped size (Link.Reaches.tail _ _ _ _)

private theorem little (a : RAM) (p : Nat) :
    rv.join (rv.left (readLE a 1 (p+1)) 8) (readLE a 1 p) = readLE a 2 p := by
  have lo : readLE a 1 p < 256 := read_fits a 1 _
  have hi : readLE a 1 (p+1) < 256 := read_fits a 1 _
  have fits : readLE a 1 (p+1) <<< 8 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  change ((readLE a 1 (p+1) <<< 8) % 2^64 ||| readLE a 1 p) = _
  rw [Nat.mod_eq_of_lt fits, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) lo, Nat.shiftLeft_eq]
  simp only [readLE]
  omega

private theorem PluralCode.inlineSize (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+127) w a)
    (c : Cursor domain v w pc a i n pool lengths b first f j)
    (ptr : w 5 = p) (room : p+2 < 2^64) (mapped : Mapped domain 2 p)
    (size : readLE a 2 p = xs.length) :
    Found text domain s v pc start a i n pool lengths b first f j (p+2) xs.length := by
  let t := prefixRegs rv w (readLE a 1 (p+1)) (readLE a 1 p)
  have current : Cursor domain v t pc a i n pool lengths b first f j := by
    unfold t prefixRegs
    iterate 5 refine Cursor.temp ?_ _ _ (by decide)
    exact c
  have out : t 5 = p+2 := by
    change rv.plus (w 5) 2 = _
    rw [ptr]
    exact Nat.mod_eq_of_lt room
  refine ⟨fuel+6, _, current, out, (little a p).trans size, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.prefixed, ptr, show rv.plus p 1 = p+1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun r lo hi => mapped r (by omega) (by omega))
    (rfl : readLE a 1 (p+1) = _) (Link.Reaches.load (fun r lo hi => mapped r lo (by omega))
      (rfl : readLE a 1 p = _) (Link.Reaches.tail _ _ _ _))

private theorem PluralCode.declared (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+122) w a)
    (c : Cursor domain v w pc a i n pool lengths b first f j)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (writes : PluralWrites v pool 0 64 a m)
    (row : SourceOp.Row domain m pool arena b first k) :
    ∃ u, Cursor domain v u pc a i n pool lengths b first f j ∧ u 5 = w 5 ∧
      Link.AtPC text domain s (fuel+3) (if b.stride = b.width then start+125 else start+127) u a := by
  have := row.room
  have := row.limit
  have := Nat.mul_le_mul_right b.stride (show 1 ≤ b.capacity by have := row.cursor; omega)
  have width : b.width < 1024 := Nat.mod_lt _ (by decide)
  have signed : rv.signed 32 b.width = b.width := if_pos (by omega)
  have stride : rv.addWord b.stride 0 = b.stride := by
    change sx 32 ((b.stride+0)%2^32) = _
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
  let u := put (put w 6 b.width) 7 b.stride
  have current : Cursor domain v u pc a i n pool lengths b first f j :=
    (c.temp 6 _ (by decide)).temp 7 _ (by decide)
  refine ⟨u, current, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.width, c.row, c.stride, stride,
    show rv.plus pool 16 = pool+16 from Nat.mod_eq_of_lt (by omega)]
  have eq : readLE a 4 (pool+16) = b.width := (input.readAgain writes (by omega)).trans row.width
  refine Link.Reaches.load (fun r lo hi => row.mapped r (by omega) (by omega)) eq ?_
  dsimp only
  rw [signed]
  change Link.Reaches _ (if b.stride ≠ b.width then .tail (address (start+127)) u
    else .tail (address (start+125)) u) _ _
  by_cases fixed : b.stride = b.width
  · rw [if_pos fixed, if_neg (show ¬ b.stride ≠ b.width from fun h => h fixed)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg fixed, if_pos fixed]
  exact Link.Reaches.tail _ _ _ _

theorem PluralCode.lookup (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+111) w a)
    (c : Cursor domain v w pc a i n pool lengths b first f j)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (writes : PluralWrites v pool 0 64 a m)
    (row : FirstRow domain v m pool lengths arena bank b first valid)
    (item : bank.values[f]? = some xs) :
    let idx := Deque.index first f b.capacity
    let ptr := SourceOp.payloadPtr b lengths (SourceOp.slotPtr arena b idx)
    Found text domain s v pc start a i n pool lengths b first f j ptr xs.length := by
  have live := (List.getElem?_eq_some_iff.mp item).choose
  obtain ⟨t, current, idx, ptr, ready⟩ :=
    code.locate (bank := bank) image hit c input writes row.data live
  cases (row.values writes f xs item).1 with
  | table present room mapped size _ _ _ =>
    rw [if_neg present] at ready
    have small := Nat.lt_of_lt_of_le
      (SourceOp.wrapped.small row.data.cursor (Nat.lt_of_lt_of_le live row.data.live)) row.data.small
    simpa [SourceOp.payloadPtr, present] using
      code.external (xs := xs) image ready current idx ptr small room mapped size
  | fixed absent fixed size _ _ _ =>
    rw [if_pos absent] at ready
    obtain ⟨u, held, same, width⟩ := code.declared image ready current input writes row.data
    rw [if_pos fixed] at width
    have len : rv.plus (u 14) 0 = xs.length := by
      rw [held.stride, fixed, size]
      exact Nat.mod_eq_of_lt (by have := (row.values writes f xs item).2.1; omega)
    simp only [SourceOp.payloadPtr, fixed, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    exact ⟨_, _, held.temp 6 _ (by decide), same.trans ptr, len,
      width.then_tail image (by decide) (code.fixed rv u)⟩
  | prefixed absent variableWidth mapped size borrow _ _ =>
    rw [if_pos absent] at ready
    obtain ⟨_, held, same, width⟩ := code.declared image ready current input writes row.data
    rw [if_neg variableWidth] at width
    have := borrow.room
    simpa [SourceOp.payloadPtr, absent, variableWidth] using
      code.inlineSize (xs := xs) image width held (same.trans ptr) (by omega) mapped size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
