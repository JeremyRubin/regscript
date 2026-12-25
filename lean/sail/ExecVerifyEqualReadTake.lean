import ExecVerifyEqualReadLength

/-! On a scanned literal rs_take always succeeds, including an
  empty span. The descriptor stores preserve the signed tag, so
  the final branch cannot re-enter source selection. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier ReleaseEqualFields

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a z : RAM}
  {text : List Nat} {pc start fuel byte take source p len : Nat} {bs xs rest : List UInt8}
  {tag n : UInt8}

namespace EqualRead

private theorem resume (code : EqualRead (loadLinked text 0) start byte take source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+534) w m)
    (active : EqualActive domain v w pc m) (ok : w 10 = 1)
    (mapped : Mapped domain 1648 (base v))
    (tagSlot : readLE m 1 (base v+1583) = (literalTag n).toNat) :
    ∃ k t, EqualActive domain v t pc m ∧ Link.AtPC text domain s k (start+465) t m := by
  have test := code.valid w
  rw [ok, if_neg (by decide)] at test
  have next := hit.then_tail image (by decide) test
  have := active.stack.top
  have := active.stack.fits 2
  let t := put w 10 (rv.signed 8 (literalTag n).toNat)
  have branch : Link.AtPC text domain s (fuel+1+2) (start+537) t m := by
    apply next.then_segment image (by decide)
    rw [code.signed, active.sp,
      show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) tagSlot ?_
    have highBit := (WalkBatch.Equality.tag_bits (literalTag n)).1.mpr (high n)
    dsimp only
    rw [if_neg (show ¬ rv.signedKey (t 10) ≥ rv.signedKey 0 from Nat.not_le_of_gt highBit)]
    exact Link.Reaches.tail _ _ _ _
  exact ⟨_, t, active.put _ _ (by decide), branch.then_tail image (by decide) (code.jump _)⟩

theorem literal (code : EqualRead (loadLinked text 0) start byte take source)
    (leaf : Link.Leaf text take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (start+530) w m)
    (active : EqualActive domain v w pc m)
    (width : w 11 = xs.length) (tagSlot : readLE m 1 (base v+1583) = (literalTag n).toNat)
    (mapped : Mapped domain 1648 (base v))
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (wire : Mapped domain len p)
    (nonnull : p ≠ 0) (room : p+len < 2^64) (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m (xs++rest)) :
    ∃ a k t, EqualScratch v a m ∧ OperandReader (v 11) p len a rest ∧ EqualActive domain v t pc a ∧
      ∃ ptr, readLE a 8 (base v+16) = ptr ∧ readLE a 8 (base v+24) = xs.length ∧
        SourceOp.Borrow domain a ptr xs ∧ p ≤ ptr ∧ ptr+xs.length ≤ p+len ∧
        Link.AtPC text domain s k (start+465) t a := by
  have image := leaf.toImage
  have setup := hit.then_tail image (by decide) (code.span rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.borrow _)
  let t := put (args rv w 18) 1 (address (start+534))
  have live : EqualActive domain v t pc m :=
    ((active.put 12 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide)
  have := active.stack.top
  have := active.stack.fits 2
  have rd : t 10 = v 11 := by
    change rv.plus (w 18) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dst : t 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have count : t 11 = xs.length := width
  let bs := xs++rest
  let pos := len-bs.length
  have total : pos+bs.length = len := Nat.sub_add_cancel input.remaining
  have size : pos+bs.length < 2^64 := by omega
  have fits : xs.length ≤ bs.length := by simp [bs]
  obtain ⟨_, steps, ready, ram⟩ := call
  obtain ⟨u, saved, ok, cpu, more, result⟩ := verifier_take (r := t) (pc := start+534)
    leaf ready ram rfl (by rw [rd]; exact input.room) (by omega) size (by omega)
    (by rw [rd]; exact header) (data := p) (by rw [rd]; exact input.data)
    (by rw [rd, total]; exact input.size) (by rw [rd]; exact input.pos)
  rw [count, if_pos fits] at ok
  rw [rd, dst, count] at result
  let a := Take.after m (v 11) (base v+16) p pos xs.length bs.length
  let ptr := p+pos
  have keep (i : Nat) (away : i < base v+16 ∨ base v+32 ≤ i)
      (cursor : i < v 11+16 ∨ v 11+24 ≤ i) : a i = m i :=
    Take.outside _ _ _ _ _ _ _ _ cursor (.inr away)
  have same : EqualScratch v a m := fun i away _ => keep i away
  have newTag : readLE a 1 (base v+1583) = (literalTag n).toNat :=
    (read_same _ _ (fun i lo hi => keep i (by omega) (by omega))).trans tagSlot
  have back : Link.AtPC text domain s (fuel+2+2+18) (start+534) u a :=
    ⟨cpu, steps.append more, result⟩
  obtain ⟨k, r, held, done⟩ :=
    code.resume image back (live.retain saved above same) ok mapped newTag
  have fields := Take.span (rd := v 11) (dst := base v+16) m p size fits (by omega)
    (Or.inl (by omega))
  rw [RVReader.borrowed, if_neg nonnull, Nat.mod_eq_of_lt (by omega)] at fields
  refine ⟨a, k, r, same, ?_, held, ptr, fields.1, fields.2, ?_,
    Nat.le_add_right _ _, by unfold ptr; omega, done⟩
  · have before : OperandReader (v 11) p len (Take.output m (base v+16) p pos xs.length) bs := by
      apply input.keep
      intro i scope
      rw [Take.output, if_neg (by omega), store_outside _ _ _ _ _ (by omega),
        store_outside _ _ _ _ _ (by omega)]
    unfold a Take.after
    rw [if_pos fits]
    simpa only [OperandReader.advance, pos, bs, List.drop_left] using before.skip fits
  have := input.separate
  refine ⟨by unfold ptr; omega, ?_, ?_⟩
  · unfold ptr
    exact fun i lo hi => wire i (by omega) (by omega)
  intro i b item
  have := (List.getElem?_eq_some_iff.mp item).choose
  have found := input.bytes i b (by rwa [List.getElem?_append_left this])
  exact (read_same _ _ (fun k lo hi => keep k (by unfold ptr at *; omega)
    (by unfold ptr at *; omega))).trans found

end EqualRead

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
