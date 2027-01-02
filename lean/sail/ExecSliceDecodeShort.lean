import ExecSliceDecodeFlags

/-! The compact width tag overrides the default with two, four or
  eight. The selector and both flags survive this minimality check. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 125000

open WalkBatch ReleaseSliceFields

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {slice pc fuel ptr : Nat} {a b c d : UInt8} {f : Fields} {indexed : Bool}

private theorem shortProgram (a : UInt8) :
    rv.ltU (rv.plus (rv.mask (rv.signed 8 a.toNat) (2^64-65)) 113) 1 =
      (a == 0x8f || a == 0xcf).toNat :=
  (show ∀ i : Fin 256, rv.ltU (rv.plus (rv.mask (rv.signed 8 i.val) (2^64-65)) 113) 1 =
    (UInt8.ofFin i == 0x8f || UInt8.ofFin i == 0xcf).toNat by decide +kernel) a.toFin

private theorem implicitBits (op : Alu) (w : Registers) :
    let t := implicitWidth op w
    t 15 = op.right (op.left (w 13) 58) 62 ∧ t 24 = op.plus (w 10) 0 ∧
      t 14 = op.ltU (t 15) 1 ∧ t 13 = op.plus (op.mask (w 13) (2^64-65)) 113 ∧
      t 11 = w 11 ∧ t 12 = w 12 ∧ t 20 = w 20 ∧ t 22 = w 22 ∧ t 23 = w 23 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem DecodeCode.selectWidth {tag : Nat} (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+121) w m)
    (active : Tracked domain v w pc m)
    (bits : implicitWidth rv w 15 = tag) (small : tag < 4) :
    ∃ n t, Tracked domain v t pc m ∧ t 24 = Slice.width tag (implicitWidth rv w 24) ∧
      (∀ i, i ≠ 24 → i ≠ 16 → t i = implicitWidth rv w i) ∧
      Link.AtPC text domain s n (slice+130) t m := by
  have held : Tracked domain v (implicitWidth rv w) pc m := by
    unfold implicitWidth
    iterate 6 refine Tracked.put ?_ _ _ (by decide)
    exact active
  have test := code.implicit rv w
  dsimp only at test
  rw [bits] at test
  by_cases zero : tag = 0
  · rw [if_pos zero] at test
    rw [Slice.width, if_pos zero]
    exact ⟨_, _, held, rfl, fun _ _ _ => rfl, hit.then_tail image (by decide) test⟩
  rw [if_neg zero] at test
  have power := code.power rv (implicitWidth rv w)
  rw [bits, Slice.power_eq small] at power
  rw [Slice.width, if_neg zero]
  refine ⟨_, _, (held.put 16 _ (by decide)).put 24 _ (by decide), rfl, ?_,
    (hit.then_tail image (by decide) test).then_tail image (by decide) power⟩
  intro i lo hi
  simp only [put, lo, hi, ↓reduceIte]

private theorem DecodeCode.choose (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+121) w m)
    (active : Tracked domain v w pc m) (fields : ScalarFields w true ptr a b c) :
    ∃ n t, Tracked domain v t pc m ∧ t 24 = Slice.width (Slice.tag a) (Slice.usual a c) ∧
      t 10 = Slice.usual a c ∧ t 14 = rv.ltU (Slice.tag a) 1 ∧
      rv.ltU (t 13) 1 = (a == 0x8f || a == 0xcf).toNat ∧
      t 11 = w 11 ∧ t 12 = w 12 ∧ t 20 = w 20 ∧ t 22 = w 22 ∧ t 23 = w 23 ∧
      Link.AtPC text domain s n (slice+130) t m := by
  obtain ⟨tag, first, implicitCode, program, s, i, l, x, b'⟩ := implicitBits rv w
  rw [fields.flags, (Slice.tag_bits a).1] at tag
  rw [fields.inferred, show rv.plus (Slice.usual a c) 0 = Slice.usual a c from
    Nat.mod_eq_of_lt (Nat.lt_trans (Slice.usual_small a c) (by decide : 256 < 2^64))] at first
  rw [tag] at implicitCode
  have flag := congrArg (rv.ltU · 1) program
  rw [fields.flags, shortProgram] at flag
  obtain ⟨n, t, live, width, kept, done⟩ :=
    code.selectWidth image hit active tag (Slice.tag_small a)
  rw [first] at width
  refine ⟨n, t, live, width, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, done⟩
  · exact (kept 10 (by decide) (by decide)).trans fields.inferred
  · exact (kept 14 (by decide) (by decide)).trans implicitCode
  · rw [kept 13 (by decide) (by decide)]
    exact flag
  · exact (kept 11 (by decide) (by decide)).trans s
  · exact (kept 12 (by decide) (by decide)).trans i
  · exact (kept 20 (by decide) (by decide)).trans l
  · exact (kept 22 (by decide) (by decide)).trans x
  exact (kept 23 (by decide) (by decide)).trans b'

private theorem checkShort (valid : Slice.valid (Slice.tag a) (Slice.usual a c))
    (width : w 24 = Slice.width (Slice.tag a) (Slice.usual a c))
    (usual : w 10 = Slice.usual a c) (tag : w 14 = rv.ltU (Slice.tag a) 1) :
    shortFields rv w 14 ≠ 0 := by
  have check : rv.mask (shortFields rv w 14) 1 = 1 := by
    change rv.mask (rv.join (w 14)
      (rv.ltU 0 (rv.xor (rv.addWord (w 24) 0) (rv.addWord (w 10) 0)))) 1 = 1
    rw [tag, width, usual]
    exact (Slice.checkWidth_eq (Slice.tag_small a) (Slice.usual_small a c)).trans (if_pos valid)
  intro bad
  rw [bad] at check
  contradiction

theorem DecodeCode.shortRun (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+98) w m)
    (active : Tracked domain v w pc m) (status : w 10 = 1) (kind : w 19 = 48)
    (raw : Borrowed domain (base v) ptr 3 m [a,b,c])
    (decoded : ReleaseSliceFields.decode .short [a,b,c] = some f) :
    ∃ n t, Tracked domain v t pc m ∧ Decoded t f ∧ Link.AtPC text domain s n (slice+142) t m := by
  simp only [ReleaseSliceFields.decode, guard] at decoded
  by_cases valid : Slice.valid (Slice.tag a) (Slice.usual a c)
  case neg =>
    unfold Slice.valid Slice.width Slice.tag Slice.usual at valid
    rw [if_neg valid] at decoded
    contradiction
  have criterion := valid
  unfold Slice.valid Slice.width Slice.tag Slice.usual at criterion
  rw [if_pos criterion] at decoded
  cases decoded
  obtain ⟨_, _, held, fields, setup⟩ :=
    code.readFlags (short := true) image hit active status kind raw (by decide)
  obtain ⟨_, r, live, width, usual, tag, program, selector, index, len, start, bytes, chosen⟩ :=
    code.choose image setup held fields
  have done : Tracked domain v (shortFields rv r) pc m := by
    unfold shortFields
    iterate 6 refine Tracked.put ?_ _ _ (by decide)
    exact live
  refine ⟨_, _, done, ?_, chosen.then_tail image (by decide) (code.short rv r)⟩
  refine ⟨width, len.trans fields.length, start.trans fields.start,
    selector.trans fields.selector, bytes.trans fields.bytes, program, ?_,
    checkShort valid width usual tag⟩
  exact (congrArg (·%2) index).trans fields.indexed

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
