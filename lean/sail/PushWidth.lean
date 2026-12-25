import PushSelect

/-! The default bank uses a separate length table. With no table,
  equal width and stride identify a fixed-size slot. The linked
  decoder tests this by combining two XOR comparisons. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w : Registers} {push fuel pc pool row ptr len n first count arena lengths : Nat}
  {b : ReleaseDirectory.Bank}

def fixedWidth (lengths : Nat) (b : ReleaseDirectory.Bank) : Nat :=
  if lengths = 0 ∧ b.stride = b.width then 1 else 0

structure WidthCode (code : List Insn) (push : Nat) : Prop where
  lengths : ∀ op w, runSegment code op 2 (push+17) w =
    .read 8 (op.plus (w 10) 1560) fun p =>
      if p = 0 then .tail (address (push+22)) (put w 14 p)
      else .tail (address (push+19)) (put w 14 p)
  table : ∀ op w, runSegment code op 3 (push+19) w =
    .read 4 (op.plus (w 8) 16) fun width =>
      .tail (address (push+26)) (put (put w 11 (op.signed 32 width)) 16 (op.plus 0 0))
  inline : ∀ op w, runSegment code op 4 (push+22) w =
    .read 4 (op.plus (w 8) 16) fun width =>
    .read 4 (op.plus (w 8) 20) fun stride =>
      let t := put (put w 11 (op.signed 32 width)) 16 (op.signed 32 stride)
      let t := put t 16 (op.xor (t 16) (t 11))
      .tail (address (push+26)) (put t 16 (op.ltU (t 16) 1))
  size : ∀ op w, runSegment code op 4 (push+26) w =
    let t := put w 11 (op.left (w 11) 32)
    let t := put (put t 17 (op.right (t 11) 32)) 11 (op.plus 0 0)
    if t 17 < t 13 then .tail (address (push+79)) t else .tail (address (push+30)) t
  exactSize : ∀ op w, runSegment code op 4 (push+30) w =
    let t := put w 17 (op.xor (w 13) (w 17))
    let t := put t 17 (op.ltU 0 (t 17))
    let t := put t 17 (op.mask (t 16) (t 17))
    if t 17 ≠ 0 then .tail (address (push+79)) t else .tail (address (push+34)) t

private theorem xorZero (i j : Nat) : rv.xor i j = 0 ↔ i = j := by
  change (i ^^^ j) = 0 ↔ _
  constructor
  · intro h
    have also := congrArg (fun x => x ^^^ j) h
    simpa [Nat.xor_assoc] using also
  rintro rfl
  exact Nat.xor_self _

structure Checked (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (pool row ptr len count lengths : Nat) (b : ReleaseDirectory.Bank) : Prop
    extends Selected domain v w pc m pool row ptr len count where
  table : w 14 = lengths
  fixedEq : w 16 = fixedWidth lengths b

theorem WidthCode.mode (code : WidthCode (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (push+17) w m)
    (fields : Selected domain v w pc m pool row ptr len count)
    (memory : Pool domain m pool n) (table : readLE m 8 (pool+1560) = lengths)
    (data : SourceOp.Row domain m row arena b first count) :
    ∃ f t, Checked domain v t pc m pool row ptr len count lengths b ∧ t 11 = b.width ∧
      Link.AtPC text domain s f (push+26) t m := by
  have := memory.room
  have := data.room
  have width : b.width < 1024 := Nat.mod_lt _ (by decide)
  have sign : rv.signed 32 b.width = b.width := if_pos (by omega)
  have size : rv.plus (w 8) 16 = row+16 := by rw [fields.bankPtr]; exact Nat.mod_eq_of_lt (by omega)
  have mapped : Mapped domain 4 (row+16) := fun i lo hi => data.mapped i (by omega) (by omega)
  have loaded : Link.AtPC text domain s (fuel+2) (if lengths = 0 then push+22 else push+19)
      (put w 14 lengths) m := by
    apply hit.then_segment image (by decide)
    rw [code.lengths, fields.poolPtr,
      show rv.plus pool 1560 = pool+1560 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => memory.mapped i (by omega) (by omega)) table ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have frame := (fields.write 14 lengths (by decide)).write 11 b.width (by decide)
  by_cases absent : lengths = 0
  · rw [if_pos absent] at loaded
    have := data.limit
    have := Nat.mul_le_mul_right b.stride (show 1 ≤ b.capacity from Nat.le_trans
      (Nat.succ_le_succ (Nat.zero_le _)) data.cursor)
    have stride : rv.signed 32 b.stride = b.stride := if_pos (by omega)
    have test : rv.ltU (rv.xor b.stride b.width) 1 = fixedWidth lengths b := by
      change (if rv.xor b.stride b.width < 1 then 1 else 0) = _
      simp only [fixedWidth, absent, true_and, Nat.lt_one_iff, xorZero]
    let r := put (put (put (put w 14 lengths) 11 b.width) 16 b.stride) 16 (rv.xor b.stride b.width)
    have saved := ((frame.write 16 b.stride (by decide)).write 16 (rv.xor b.stride b.width)
      (by decide)).write 16 (fixedWidth lengths b) (by decide)
    refine ⟨fuel+2+4, put r 16 (fixedWidth lengths b), ⟨⟨saved, fields.bankPtr, fields.poolPtr,
      fields.data, fields.size, fields.countEq⟩, rfl, rfl⟩, rfl, ?_⟩
    apply loaded.then_segment image (by decide)
    rw [code.inline, show put w 14 lengths 8 = w 8 from rfl, size, fields.bankPtr,
      show rv.plus row 20 = row+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load mapped data.width (.load
      (fun i lo hi => data.mapped i (by omega) (by omega)) data.stride ?_)
    dsimp only
    rw [sign, stride]
    change Link.Reaches _ (.tail _ (put r 16 (rv.ltU (rv.xor b.stride b.width) 1))) _ _
    rw [test]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg absent] at loaded
  refine ⟨fuel+2+3, _, ⟨⟨frame.write 16 0 (by decide), fields.bankPtr, fields.poolPtr, fields.data,
    fields.size, fields.countEq⟩, rfl, by change 0 = _; simp [fixedWidth, absent]⟩, rfl, ?_⟩
  apply loaded.then_segment image (by decide)
  rw [code.table, show put w 14 lengths 8 = w 8 from rfl, size]
  refine Link.Reaches.load mapped data.width ?_
  rw [sign]
  exact Link.Reaches.tail _ _ _ _

abbrev Accepts (lengths : Nat) (b : ReleaseDirectory.Bank) (len : Nat) :=
  len ≤ b.width ∧ (fixedWidth lengths b = 1 → len = b.width)

private theorem exactTest :
    rv.mask (fixedWidth lengths b) (rv.ltU 0 (rv.xor len b.width)) = 0 ↔
      (fixedWidth lengths b = 1 → len = b.width) := by
  have h : 0 < rv.xor len b.width ↔ len ≠ b.width := by
    rw [Nat.pos_iff_ne_zero, ne_eq, xorZero]
  change _ &&& (if 0 < rv.xor len b.width then 1 else 0) = 0 ↔ _
  simp only [h, fixedWidth]
  split <;> split <;> first | decide | simp_all

theorem WidthCode.accepts (code : WidthCode (loadLinked text 0) push)
    (layout : Layout (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (push+26) w m)
    (fields : Checked domain v w pc m pool row ptr len count lengths b) (width : w 11 = b.width) :
    if Accepts lengths b len then
      ∃ t, Checked domain v t pc m pool row ptr len count lengths b ∧
        Link.AtPC text domain s (fuel+8) (push+34) t m
    else Batch.CallResult text domain s v pc m false := by
  have small : b.width < 1024 := Nat.mod_lt _ (by decide)
  have trunc : rv.right (rv.left b.width 32) 32 = b.width := by
    simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  let t := put (put (put w 11 (rv.left b.width 32)) 17 b.width) 11 0
  have stage : Link.AtPC text domain s (fuel+4)
      (if b.width < len then push+79 else push+30) t m := by
    apply hit.then_segment image (by decide)
    rw [code.size, width]
    simp only [put, show (17:Nat) ≠ 11 from by decide, show (13:Nat) ≠ 11 from by decide,
      show (13:Nat) ≠ 17 from by decide, ↓reduceIte, trunc, fields.size]
    split <;> exact Link.Reaches.tail _ _ _ _
  have frame := ((fields.write 11 (rv.left b.width 32) (by decide)).write 17 b.width
    (by decide)).write 11 0 (by decide)
  by_cases large : b.width < len
  · rw [if_neg (fun h => Nat.not_le_of_lt large h.1)]
    rw [if_pos large] at stage
    exact ⟨_, frame.finish layout image stage (ok := false) rfl⟩
  rw [if_neg large] at stage
  let x := rv.xor len b.width
  let y := rv.ltU 0 x
  let z := rv.mask (fixedWidth lengths b) y
  let r := put (put (put t 17 x) 17 y) 17 z
  have next : Link.AtPC text domain s (fuel+8) (if z ≠ 0 then push+79 else push+34) r m := by
    apply stage.then_segment image (k := 4) (by decide)
    rw [code.exactSize, show t 13 = len from fields.size, show t 17 = b.width from rfl]
    dsimp only
    rw [show put t 17 x 17 = x from rfl,
      show put (put t 17 x) 17 y 16 = fixedWidth lengths b from fields.fixedEq,
      show put (put t 17 x) 17 y 17 = y from rfl]
    change Link.Reaches _ (if z ≠ 0 then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have kept := ((frame.write 17 x (by decide)).write 17 y (by decide)).write 17 z (by decide)
  have accept : z = 0 ↔ Accepts lengths b len := by
    rw [Accepts, and_iff_right (Nat.le_of_not_lt large)]
    exact exactTest
  split
  · rename_i good
    rw [if_neg (fun ne => ne (accept.mpr good))] at next
    exact ⟨_, ⟨⟨kept, fields.bankPtr, fields.poolPtr, fields.data, fields.size, fields.countEq⟩,
      fields.table, fields.fixedEq⟩, next⟩
  rename_i bad
  rw [if_pos (fun eq => bad (accept.mp eq))] at next
  exact ⟨_, kept.finish layout image next (ok := false) rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
