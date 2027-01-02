import ExecSliceDecodeFlags

/-! Selectors above fourteen require the scalar form. Other selectors
  check that the explicit width has no short representation. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch ReleaseSliceFields

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {slice pc fuel ptr : Nat} {a b c d : UInt8} {f : Fields} {indexed : Bool}

private theorem widthMask (n : Nat) (bound : n ≤ 8)
    (two : n ≠ 2) (four : n ≠ 4) (eight : n ≠ 8) :
    rv.mask (rv.right (rv.plus 0 276) (n%64)) 1 = 0 :=
  (show ∀ i : Fin 9, i.val ≠ 2 → i.val ≠ 4 → i.val ≠ 8 →
    rv.mask (rv.right (rv.plus 0 276) (i.val%64)) 1 = 0 by decide +kernel)
      ⟨n, by omega⟩ two four eight

private theorem DecodeCode.scalarExit (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if 14 ≥ w 11 then slice+214 else slice+141) w m)
    (active : Tracked domain v w pc m)
    (long : 15 ≤ w 11 ∨ (w 24 ≠ w 10 ∧ w 24 ≠ 2 ∧ w 24 ≠ 4 ∧ w 24 ≠ 8)) :
    ∃ n t, Tracked domain v t pc m ∧ t 13 = 0 ∧
      (∀ i, i ≠ 10 → i ≠ 13 → t i = w i) ∧ Link.AtPC text domain s n (slice+142) t m := by
  by_cases small : 14 ≥ w 11
  · rw [if_pos small] at hit
    obtain ⟨diff, two, four, eight⟩ := long.resolve_left (by omega)
    have check := code.same w
    rw [if_neg (Ne.symm diff)] at check
    have test := code.large rv w
    let t := put (put w 10 (rv.plus 0 8)) 13 (rv.plus 0 0)
    have held : Tracked domain v t pc m :=
      (active.put 10 _ (by decide)).put 13 _ (by decide)
    have ready : Link.AtPC text domain s (fuel+1+3)
        (if 8 < w 24 then slice+142 else slice+218) t m := by
      dsimp only at test
      rw [show put (put w 10 (rv.plus 0 8)) 13 (rv.plus 0 0) 10 = 8 from rfl,
        show put (put w 10 (rv.plus 0 8)) 13 (rv.plus 0 0) 24 = w 24 from rfl] at test
      split <;> rename_i branch
      · rw [if_pos branch] at test
        exact (hit.then_tail image (by decide) check).then_tail image (by decide) test
      rw [if_neg branch] at test
      exact (hit.then_tail image (by decide) check).then_tail image (by decide) test
    by_cases large : 8 < w 24
    · rw [if_pos large] at ready
      refine ⟨_, _, held, rfl, ?_, ready⟩
      intro i a b
      simp only [t, put, a, b, ↓reduceIte]
    rw [if_neg large] at ready
    have last := code.small rv t
    have bit : smallWidth rv t 10 = 0 := widthMask (w 24) (by omega) two four eight
    dsimp only at last
    rw [if_pos bit] at last
    refine ⟨_, _, ?_, rfl, ?_, ready.then_tail image (by decide) last⟩
    · unfold smallWidth
      iterate 3 refine Tracked.put ?_ _ _ (by decide)
      exact held
    intro i a b
    simp only [smallWidth, t, put, a, b, ↓reduceIte]
  rw [if_neg small] at hit
  refine ⟨_, _, active.put 13 _ (by decide), rfl, ?_,
    hit.then_tail image (by decide) (code.scalar rv w)⟩
  exact fun _ _ ne => if_neg ne

theorem DecodeCode.scalarRun (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+98) w m)
    (active : Tracked domain v w pc m) (status : w 10 = 1) (kind : w 19 = 0)
    (raw : Borrowed domain (base v) ptr 4 m [a,b,c,d])
    (decoded : ReleaseSliceFields.decode .scalar [a,b,c,d] = some f) :
    ∃ n t, Tracked domain v t pc m ∧ Decoded t f ∧ Link.AtPC text domain s n (slice+142) t m := by
  simp only [ReleaseSliceFields.decode, guard] at decoded
  split at decoded <;> try contradiction
  rename_i long
  cases decoded
  obtain ⟨n, r, held, fields, setup⟩ :=
    code.readFlags (short := false) image hit active status kind raw (by decide)
  change Link.AtPC text domain s n (slice+137) r m at setup
  let t := explicitWidth rv r d.toNat
  have selector : t 11 = a.toNat%64 := fields.selector.trans
    (show (a &&& 63).toNat = a.toNat%64 from Nat.and_two_pow_sub_one_eq_mod _ 6)
  have step : Link.AtPC text domain s (n+4) (if 14 ≥ t 11 then slice+214 else slice+141) t m := by
    have := raw.fits
    apply setup.then_segment image (by decide)
    rw [code.explicit, fields.data, show rv.plus ptr 3 = ptr+3 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => raw.mapped i (by omega) (by omega))
      (raw.bytes 3 (by decide) d rfl) ?_
    dsimp only
    rw [show explicitWidth rv r d.toNat 13 = 14 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Tracked domain v t pc m := by
    unfold t explicitWidth
    iterate 3 refine Tracked.put ?_ _ _ (by decide)
    exact held
  obtain ⟨_, u, final, program, kept, out⟩ := code.scalarExit image step live (by
    rw [selector, show t 24 = d.toNat from rfl, show t 10 = Slice.usual a c from fields.inferred]
    exact long)
  refine ⟨_, _, final, ?_, out⟩
  refine ⟨(kept 24 (by decide) (by decide)).trans rfl,
    (kept 20 (by decide) (by decide)).trans fields.length,
    (kept 22 (by decide) (by decide)).trans fields.start,
    (kept 11 (by decide) (by decide)).trans fields.selector,
    (kept 23 (by decide) (by decide)).trans fields.bytes, program, ?_, ?_⟩
  · rw [kept 12 (by decide) (by decide)]
    exact fields.indexed
  rw [kept 14 (by decide) (by decide)]
  exact Nat.one_ne_zero

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
