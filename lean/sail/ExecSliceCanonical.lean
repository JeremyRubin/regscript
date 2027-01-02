import ExecSliceChargeOffset

/-! Canonicality checks happen only during execution. Scanning can skip
a two-byte selector or its longer alias without inspecting the source. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseSliceFields

def indexAlias (a : UInt8) (f : Fields) : Bool :=
  decide ((a.toNat/16 = 4 ∨ a.toNat/16 = 12) ∧ f.start = 0 ∧ 1 ≤ f.length ∧ f.length ≤ 48)

def bitAlias (a : UInt8) (f : Fields) : Bool :=
  decide (a.toNat/16 = 3 ∧ ((f.start < 64 ∧ f.length = 1) ∨
    (f.start = 0 ∧ 2 ≤ f.length ∧ f.length ≤ 56)))

def invalid (form : Form) (a : UInt8) (f : Fields) : Bool :=
  if formCode form ≠ 48 then false
  else if a.toNat%16 = 15 then
    decide (64 ≤ a.toNat ∧ a.toNat < 128 ∧ ¬ (2 ≤ f.length ∧ f.length ≤ 56))
  else bitAlias a f || indexAlias a f

namespace ChargeCode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc slice fuel : Nat} {f : Fields} {a : UInt8}

structure Pending (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (f : Fields) : Prop extends Active domain v w pc m, Positioned w f f.start where
  index : w 12%2 = f.indexed.toNat

theorem Pending.write (h : Pending domain v w pc m f) (i x : Nat)
    (ok : i = 10 ∨ i = 14 ∨ i = 15 ∨ i = 16) :
    Pending domain v (put w i x) pc m f := by
  rcases ok with rfl|rfl|rfl|rfl <;>
    exact ⟨h.toActive.put _ _ (by decide), ⟨h.width, h.length, h.start, h.selector,
      h.bytes, h.program⟩, h.index⟩

def Checked (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc slice : Nat) (m : RAM) (f : Fields) (bad : Bool) : Prop :=
  if bad then PolicyOp.Answer text domain s v pc m false
  else ∃ n t, Pending domain v t pc m f ∧ Link.AtPC text domain s n (slice+182) t m

private theorem indexTest (a : UInt8) :
    rv.mask a.toNat 112 = rv.plus 0 64 ↔ a.toNat/16 = 4 ∨ a.toNat/16 = 12 :=
  (show ∀ i : Fin 256, rv.mask i.val 112 = rv.plus 0 64 ↔
      i.val/16 = 4 ∨ i.val/16 = 12 by decide +kernel) a.toFin

private theorem indexRange {n : Nat} (len : n < 1024) :
    rv.plus 0 (2^64-49) < rv.plus n (2^64-49) ↔ 1 ≤ n ∧ n ≤ 48 := by
  simp only [rv, add]
  omega

private theorem bitRange {n : Nat} (len : n < 1024) :
    rv.plus n (2^64-2) < rv.plus 0 55 ↔ 2 ≤ n ∧ n ≤ 56 := by
  simp only [rv, add]
  omega

private theorem compactRange {n : Nat} (len : n < 1024) :
    rv.plus n (2^64-57) < rv.plus 0 (2^64-55) ↔ ¬ (2 ≤ n ∧ n ≤ 56) := by
  simp only [rv, add]
  omega

private theorem indexProjected (op : Alu) (w : Registers) :
    let q := put (put w 10 (op.plus (w 20) (2^64-49))) 14 (op.plus 0 (2^64-49))
    q 10 = op.plus (w 20) (2^64-49) ∧ q 14 = op.plus 0 (2^64-49) :=
  ⟨rfl,rfl⟩

private theorem indexedGuard (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+175) w m)
    (live : Pending domain v w pc m f) (raw : w 10 = a.toNat)
    (pos : w 14 = f.start) (len : f.length < 1024) :
    Checked text domain s v pc slice m f (indexAlias a f) := by
  let t := put (put w 10 (rv.mask (w 10) 112)) 15 (rv.plus 0 64)
  have step := code.indexed rv w
  have held : Pending domain v t pc m f :=
    (live.write 10 _ (by decide)).write 15 _ (by decide)
  have flag : t 10 = t 15 ↔ a.toNat/16 = 4 ∨ a.toNat/16 = 12 := by
    change rv.mask (w 10) 112 = rv.plus 0 64 ↔ _
    rw [raw, indexTest]
  change _ = if t 10 ≠ t 15 then _ else _ at step
  unfold Checked indexAlias
  simp only [decide_eq_true_eq]
  by_cases mode : a.toNat/16 = 4 ∨ a.toNat/16 = 12
  case neg =>
    rw [if_pos (mt flag.mp mode)] at step
    rw [if_neg (fun bad => mode bad.1)]
    exact ⟨_, _, held, hit.then_tail image (by decide) step⟩
  rw [if_neg (fun ne => ne (flag.mpr mode))] at step
  have first := hit.then_tail image (by decide) step
  have next := code.offsetZero t
  rw [show t 14 = f.start from pos] at next
  by_cases off : f.start ≠ 0
  · rw [if_pos off] at next
    rw [if_neg (fun bad => off bad.2.1)]
    exact ⟨_, _, held, first.then_tail image (by decide) next⟩
  rw [if_neg off] at next
  have last := first.then_tail image (by decide) next
  have limit := code.short rv t
  let q := put (put t 10 (rv.plus (t 20) (2^64-49))) 14 (rv.plus 0 (2^64-49))
  have done : Pending domain v q pc m f :=
    (held.write 10 _ (by decide)).write 14 _ (by decide)
  dsimp only at limit
  obtain ⟨delta, bound⟩ := indexProjected rv t
  have alias : q 14 < q 10 ↔ ((a.toNat/16 = 4 ∨ a.toNat/16 = 12) ∧
      f.start = 0 ∧ 1 ≤ f.length ∧ f.length ≤ 48) := by
    unfold q
    rw [delta, bound, held.length, indexRange len]
    omega
  split
  · rename_i bad
    rw [if_pos (alias.mpr bad)] at limit
    exact done.toFrame.abort layout image (last.then_tail image (by decide) limit)
  rename_i good
  rw [if_neg (mt alias.mp good)] at limit
  exact ⟨_, _, done, last.then_tail image (by decide) limit⟩

private theorem spanProjected (op : Alu) (w : Registers) :
    let t := put (put w 15 (op.plus (w 20) (2^64-2))) 16 (op.plus 0 55)
    t 10 = w 10 ∧ t 14 = w 14 ∧ t 15 = op.plus (w 20) (2^64-2) ∧ t 16 = op.plus 0 55 :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem spanGuard (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+171) w m)
    (live : Pending domain v w pc m f) (raw : w 10 = a.toNat)
    (pos : w 14 = f.start) (len : f.length < 1024)
    (mode : a.toNat / 16 = 3) (single : ¬ (f.start < 64 ∧ f.length = 1)) :
    Checked text domain s v pc slice m f (bitAlias a f || indexAlias a f) := by
  have step := code.start w
  rw [pos] at step
  by_cases off : f.start ≠ 0
  · rw [if_pos off] at step
    have clear : bitAlias a f = false := by simp [bitAlias, off, single]
    rw [clear, Bool.false_or]
    exact code.indexedGuard layout image (hit.then_tail image (by decide) step) live raw pos len
  rw [if_neg off] at step
  have next := hit.then_tail image (by decide) step
  have limit := code.length rv w
  let t := put (put w 15 (rv.plus (w 20) (2^64-2))) 16 (rv.plus 0 55)
  have held : Pending domain v t pc m f :=
    (live.write 15 _ (by decide)).write 16 _ (by decide)
  obtain ⟨tag, offReg, delta, bound⟩ := spanProjected rv w
  have over : t 15 < t 16 ↔ 2 ≤ f.length ∧ f.length ≤ 56 := by
    unfold t
    rw [delta, bound, live.length, bitRange len]
  have alias : bitAlias a f = true ↔ 2 ≤ f.length ∧ f.length ≤ 56 := by
    rw [bitAlias, decide_eq_true_eq]
    omega
  dsimp only at limit
  by_cases short : 2 ≤ f.length ∧ f.length ≤ 56
  · rw [if_pos (over.mpr short)] at limit
    rw [alias.mpr short, Bool.true_or]
    exact held.toFrame.abort layout image (next.then_tail image (by decide) limit)
  rw [if_neg (mt over.mp short)] at limit
  rw [Bool.eq_false_iff.mpr (mt alias.mp short), Bool.false_or]
  have final : Link.AtPC text domain s (fuel+1+3) (slice+175) t m :=
    next.then_tail image (by decide) limit
  have done := code.indexedGuard layout image final held (a := a) (tag.trans raw) (offReg.trans pos) len
  exact done

private theorem bitGuard (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+167) w m)
    (live : Pending domain v w pc m f) (raw : w 10 = a.toNat)
    (pos : w 14 = f.start) (len : f.length < 1024)
    (mode : a.toNat / 16 = 3) :
    Checked text domain s v pc slice m f (bitAlias a f || indexAlias a f) := by
  have step := code.first rv w
  let t := put w 15 (rv.plus 0 63)
  have held : Pending domain v t pc m f := live.write 15 _ (by decide)
  change _ = if 63 < w 14 then _ else _ at step
  rw [pos] at step
  split at step
  · exact code.spanGuard layout image (hit.then_tail image (by decide) step) held raw pos len mode
      (by omega)
  have next := hit.then_tail image (by decide) step
  have test := code.bit rv t
  let u := put t 15 (rv.plus 0 1)
  have done : Pending domain v u pc m f := held.write 15 _ (by decide)
  change _ = if t 20 = 1 then _ else _ at test
  rw [held.length] at test
  split at test
  · have bad : bitAlias a f = true := by rw [bitAlias, decide_eq_true_eq]; omega
    rw [bad, Bool.true_or]
    exact done.toFrame.abort layout image (next.then_tail image (by decide) test)
  exact code.spanGuard layout image (next.then_tail image (by decide) test) done raw pos len mode
    (by omega)

private theorem fullGuard (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+163) w m)
    (live : Pending domain v w pc m f) (raw : w 10 = a.toNat)
    (start : f.start < 2^22) (len : f.length < 1024) :
    Checked text domain s v pc slice m f (bitAlias a f || indexAlias a f) := by
  have step := code.full rv w
  let t := fullRegs rv w
  have held : Pending domain v t pc m f := by
    unfold t fullRegs
    iterate 3 refine Pending.write ?_ _ _ (by decide)
    exact live
  change _ = if t 15 ≠ t 16 then _ else _ at step
  have pos : t 14 = f.start := by
    change rv.addWord (w 22) 0 = _
    rw [live.start]; simp only [rv, addw, sx]; split <;> omega
  have flag : t 15 = t 16 ↔ a.toNat/16 = 3 := by
    change rv.mask (w 10) 240 = rv.plus 0 48 ↔ _
    rw [raw]
    exact (show ∀ i : Fin 256, rv.mask i.val 240 = rv.plus 0 48 ↔ i.val/16 = 3
      by decide +kernel) a.toFin
  split at step
  · rename_i ne
    have clear : bitAlias a f = false := by simp [bitAlias, mt flag.mpr ne]
    rw [clear, Bool.false_or]
    exact code.indexedGuard layout image (hit.then_tail image (by decide) step) held raw pos len
  rename_i yes
  exact code.bitGuard layout image (hit.then_tail image (by decide) step) held raw pos len
    (flag.mp (Decidable.byContradiction yes))

private theorem signedTest (a : UInt8) :
    rv.signedKey (srai (rv.left a.toNat 56) 56) < rv.signedKey (rv.plus 0 64) ↔
      a.toNat < 64 ∨ 128 ≤ a.toNat :=
  (show ∀ i : Fin 256, rv.signedKey (srai (rv.left i.val 56) 56) < rv.signedKey (rv.plus 0 64) ↔
      i.val < 64 ∨ 128 ≤ i.val by decide +kernel) a.toFin

private theorem compactProjected (op : Alu) (w : Registers) :
    let q := put (put w 10 (op.plus (w 20) (2^64-57))) 14 (op.plus 0 (2^64-55))
    q 10 = op.plus (w 20) (2^64-57) ∧ q 14 = op.plus 0 (2^64-55) :=
  ⟨rfl,rfl⟩

private theorem compactGuard (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+155) w m)
    (live : Pending domain v w pc m f) (raw : w 10 = a.toNat) (len : f.length < 1024) :
    Checked text domain s v pc slice m f
      (decide (64 ≤ a.toNat ∧ a.toNat < 128 ∧ ¬ (2 ≤ f.length ∧ f.length ≤ 56))) := by
  let t := signRegs rv w
  have held : Pending domain v t pc m f := by
    unfold t signRegs
    iterate 3 refine Pending.write ?_ _ _ (by decide)
    exact live
  have step := code.sign rv w
  have flag : rv.signedKey (t 10) < rv.signedKey (t 14) ↔ a.toNat < 64 ∨ 128 ≤ a.toNat := by
    change rv.signedKey (srai (rv.left (w 10) 56) 56) < rv.signedKey (rv.plus 0 64) ↔ _
    rw [raw, signedTest]
  dsimp only at step
  unfold Checked
  simp only [decide_eq_true_eq]
  by_cases tiny : a.toNat < 64 ∨ 128 ≤ a.toNat
  · rw [if_pos (flag.mpr tiny)] at step
    rw [if_neg (by omega)]
    exact ⟨_, _, held, hit.then_tail image (by decide) step⟩
  rw [if_neg (mt flag.mp tiny)] at step
  have first := hit.then_tail image (by decide) step
  let q := put (put t 10 (rv.plus (t 20) (2^64-57))) 14 (rv.plus 0 (2^64-55))
  have done : Pending domain v q pc m f :=
    (held.write 10 _ (by decide)).write 14 _ (by decide)
  have limit := code.limit rv t
  have alias : q 10 < q 14 ↔
      (64 ≤ a.toNat ∧ a.toNat < 128 ∧ ¬ (2 ≤ f.length ∧ f.length ≤ 56)) := by
    obtain ⟨delta, bound⟩ := compactProjected rv t
    unfold q
    rw [delta, bound, held.length, compactRange len]
    omega
  dsimp only at limit
  split
  · rename_i bad
    rw [if_pos (alias.mpr bad)] at limit
    exact done.toFrame.abort layout image (first.then_tail image (by decide) limit)
  rename_i good
  rw [if_neg (mt alias.mp good)] at limit
  have last := first.then_tail image (by decide) limit
  exact ⟨_, _, done, last.then_tail image (by decide) (code.accepted _)⟩

structure Tag (domain : Nat → Prop) (v : Registers) (m : RAM) (a : UInt8) : Prop where
  header : Mapped domain 8 (v 11)
  mapped : Mapped domain 1 (readLE m 8 (base v))
  fits : readLE m 8 (base v) < 2^64
  byte : readLE m 1 (readLE m 8 (base v)) = a.toNat

private theorem clean {n : Nat} (bound : n < 2^64) : rv.plus n 0 = n :=
  Nat.mod_eq_of_lt bound

theorem canonical {form : Form} (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+147) w m)
    (live : Tracked domain v w pc m) (kind : v 12 = formCode form)
    (fields : Positioned w f f.start) (mode : w 12%2 = f.indexed.toNat)
    (tag : Tag domain v m a) (start : f.start < 2^22) (len : f.length < 1024) :
    Checked text domain s v pc slice m f (invalid form a f) := by
  have pending : Pending domain v w pc m f := ⟨live.toActive, fields, mode⟩
  have step := code.form rv w
  rw [live.kind, kind, show rv.plus 0 48 = 48 from rfl] at step
  let t := put w 10 48
  have held : Pending domain v t pc m f := pending.write 10 _ (by decide)
  unfold invalid
  split
  · rename_i other
    rw [if_pos other] at step
    exact ⟨_, _, held, hit.then_tail image (by decide) step⟩
  rename_i short
  rw [if_neg short] at step
  have first : Link.AtPC text domain s (fuel+2) (slice+149) t m :=
    hit.then_tail image (by decide) step
  let r := tagRegs rv t (readLE m 8 (v 11)) a.toNat
  have done : Pending domain v r pc m f := by
    unfold r tagRegs
    iterate 5 refine Pending.write ?_ _ _ (by decide)
    exact held
  have next : Link.AtPC text domain s (fuel+2+6)
      (if a.toNat%16 = 15 then slice+155 else slice+163) r m := by
    apply first.then_segment image (by decide)
    rw [code.tag, show t 18 = v 11 from live.reader,
      show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (live.stack.fits 11)]
    refine Link.Reaches.load tag.header rfl ?_
    have ptr : rv.plus (readLE m 8 (v 11)) (t 21) = readLE m 8 (base v) :=
      (Nat.mod_eq_of_lt (live.pos.symm ▸ tag.fits)).trans live.pos
    rw [ptr, clean tag.fits]
    refine Link.Reaches.load tag.mapped tag.byte ?_
    dsimp only
    rw [show tagRegs rv t (readLE m 8 (v 11)) a.toNat 14 = a.toNat%16 from
          Nat.and_two_pow_sub_one_eq_mod _ 4,
        show tagRegs rv t (readLE m 8 (v 11)) a.toNat 15 = 15 from rfl]
    by_cases low : a.toNat%16 = 15
    · rw [if_neg (fun ne => ne low), if_pos low]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos low, if_neg low]
    exact Link.Reaches.tail _ _ _ _
  split at next
  · rename_i low
    rw [if_pos low]
    exact code.compactGuard layout image next done (a := a) rfl len
  rename_i high
  rw [if_neg high]
  exact code.fullGuard layout image next done (a := a) rfl start len

end ChargeCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
