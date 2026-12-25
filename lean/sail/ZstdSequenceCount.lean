import ZstdSequenceCode
import ZstdBlockSequence

/-! Decode the one-, two- and three-byte sequence count. The two-byte
  form can encode zero (80 00), which reaches the later room check.
  The initial comparison guards both loads in the three-byte form. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def countExtra (w : Registers) (m : RAM) :=
  if sequenceByte w m < 128 then 0 else if sequenceByte w m = 255 then 2 else 1

def modeIndex (w : Registers) (m : RAM) := used w m+1+countExtra w m

def sequenceCount (w : Registers) (m : RAM) :=
  let first := sequenceByte w m
  let lo := readLE m 1 (w 11+(used w m+1))
  let hi := readLE m 1 (w 11+(used w m+2))
  if first < 128 then first else if first = 255 then 32512+hi*256+lo else (first-128)*256+lo

structure CountBase (w : Registers) (m : RAM) (t : Registers) : Prop extends Fixed w t where
  state : t 10 = w 10
  out : t 13 = w 13
  limit : t 14 = w 14
  literals : t 15 = literalCount w m
  head : t 9 = w 11+used w m

structure Counted (w : Registers) (m : RAM) (t : Registers) : Prop extends CountBase w m t where
  modes : t 20 = w 11+modeIndex w m
  left : t 18 = w 12-modeIndex w m
  count : t 26 = sequenceCount w m

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t u : Registers}
  {m : RAM} {start table fuel : Nat}

theorem sequenceByte.bound (w : Registers) (m : RAM) : sequenceByte w m < 256 := read_fits _ 1 _

theorem sequenceCount.bound (w : Registers) (m : RAM) : sequenceCount w m < 98048 := by
  have := sequenceByte.bound w m
  have := read_fits m 1 (w 11+(used w m+1))
  have := read_fits m 1 (w 11+(used w m+2))
  unfold sequenceCount
  dsimp only
  split <;> try split
  all_goals omega

private theorem CountBase.keep (h : CountBase w m t)
    (same : ∀ i, i ≠ 11 → i ≠ 12 → i ≠ 18 → i ≠ 20 → i ≠ 26 → u i = t i) :
    CountBase w m u := by
  have eq (i : Nat) (quiet : volatile i = false) (free : i ∉ slots.map Prod.fst) : u i = t i := by
    simp [volatile] at quiet
    simp [slots] at free
    apply same <;> omega
  exact ⟨⟨(eq 2 rfl (by decide)).trans h.stack,
    fun i q ne free => (eq i q free).trans (h.kept i q ne free)⟩,
    (same 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.state,
    (same 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.out,
    (same 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit,
    (same 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.literals,
    (same 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.head⟩

private theorem joined {hi lo : Nat} (a : hi < 256) (b : lo < 256) :
    rv.join (rv.left hi 8) lo = hi*256+lo := by
  change slli hi 8 ||| lo = _
  rw [slli, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (show lo < 2^8 from b), Nat.shiftLeft_eq]

private theorem unbias {x y : Nat} (small : x < 256) (wide : 128 ≤ x) (low : y < 256) :
    rv.plus (x*256+y) (2^64-32768) = (x-128)*256+y := by
  simp only [rv, add]
  omega

private theorem bias {hi lo : Nat} (a : hi < 256) (b : lo < 256) :
    rv.plus (hi*256+lo) (rv.plus 32768 (2^64-256)) = 32512+hi*256+lo := by
  rw [show rv.plus 32768 (2^64-256) = 32512 from rfl]
  simp only [rv, add]
  omega

private theorem pairStep (op : Alu) (t : Registers) (lo : Nat) :
    countPair op t lo 26 = op.plus (op.join (op.left (t 26) 8) lo) (2^64-32768) := rfl

private theorem tripleStep (op : Alu) (t : Registers) (hi lo : Nat) :
    countTriple op t hi lo 26 = op.plus (op.join (op.left hi 8) lo) (op.plus 32768 (2^64-256)) := rfl

private theorem pairCount (regs : CountBase w m t) (first : t 26 = sequenceByte w m)
    (wide : 128 ≤ sequenceByte w m) (pair : sequenceByte w m ≠ 255) :
    let lo := readLE m 1 (w 11+(used w m+1))
    CountBase w m (countPair rv t lo) ∧ countPair rv t lo 26 = sequenceCount w m := by
  have bound := sequenceByte.bound w m
  let lo := readLE m 1 (w 11+(used w m+1))
  have low : lo < 256 := read_fits _ 1 _
  refine ⟨regs.keep ?_, ?_⟩
  · intro i a b c d e
    simp only [countPair, put, a, e, ↓reduceIte]
  rw [pairStep, first, joined bound low, sequenceCount]
  rw [if_neg (by omega), if_neg pair]
  exact unbias bound wide low

private theorem tripleCount (regs : CountBase w m t) (triple : sequenceByte w m = 255) :
    let lo := readLE m 1 (w 11+(used w m+1))
    let hi := readLE m 1 (w 11+(used w m+2))
    CountBase w m (countTriple rv t hi lo) ∧ countTriple rv t hi lo 26 = sequenceCount w m := by
  let lo := readLE m 1 (w 11+(used w m+1))
  let hi := readLE m 1 (w 11+(used w m+2))
  have low : lo < 256 := read_fits _ 1 _
  have high : hi < 256 := read_fits _ 1 _
  refine ⟨regs.keep ?_, ?_⟩
  · intro i a b c d e
    simp only [countTriple, put, a, b, e, ↓reduceIte]
  rw [tripleStep, joined high low, sequenceCount]
  rw [triple, if_neg (by decide), if_pos rfl]
  exact bias high low

private theorem CountCode.extended (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Input domain w)
    (regs : CountBase w m t) (first : t 26 = sequenceByte w m)
    (data : t 11 = w 11+(used w m+1)) (wide : 128 ≤ sequenceByte w m)
    (modes : t 20 = w 11+modeIndex w m) (left : t 18 = w 12-modeIndex w m)
    (enough : modeIndex w m ≤ w 12)
    (hit : Link.AtPC text domain s fuel
      (if sequenceByte w m ≠ 255 then start+385 else start+260) t (prepared w m)) :
    ∃ r, Counted w m r ∧ Link.AtPC text domain s (fuel+8) (start+139) r (prepared w m) := by
  have := h.range
  have size := enough
  rw [modeIndex, countExtra, if_neg (by omega)] at size
  obtain ⟨cover, val⟩ := h.load (prepared.scratch w m) (used w m+1) (by split at size <;> omega)
  by_cases three : sequenceByte w m = 255
  · rw [if_neg (fun ne => ne three)] at hit
    rw [if_pos three] at size
    obtain ⟨coverHi, valHi⟩ := h.load (prepared.scratch w m) (used w m+2) (by omega)
    obtain ⟨common, result⟩ := tripleCount regs three
    refine ⟨_, ⟨common, modes, left, result⟩, ?_⟩
    apply hit.then_segment image (k := 8) (by decide)
    rw [code.triple, regs.head, show rv.plus (w 11+used w m) 2 = w 11+(used w m+2) by
      exact (Nat.mod_eq_of_lt (by omega)).trans (Nat.add_assoc _ _ _)]
    apply Link.Reaches.load coverHi valHi
    rw [show rv.plus (w 11+used w m) 1 = w 11+(used w m+1) by
      exact (Nat.mod_eq_of_lt (by omega)).trans (Nat.add_assoc _ _ _)]
    exact Link.Reaches.load cover val (Link.Reaches.tail _ _ _ _)
  rw [if_pos three] at hit
  obtain ⟨common, result⟩ := pairCount regs first wide three
  refine ⟨_, ⟨common, modes, left, result⟩, ?_⟩
  have run : Link.AtPC text domain s (fuel+6) (start+139)
      (countPair rv t (readLE m 1 (w 11+(used w m+1)))) (prepared w m) := by
    apply hit.then_segment image (k := 6) (by decide)
    rw [code.pair, data, show rv.plus (w 11+(used w m+1)) 0 = w 11+(used w m+1) from
      Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load cover val (Link.Reaches.tail _ _ _ _)
  have full := run.weaken 2
  rw [show 2+(fuel+6) = fuel+8 by omega] at full
  exact full

private theorem extensionSize (w : Registers) (m : RAM) (wide : 128 ≤ sequenceByte w m) :
    rv.plus (rv.ltU (rv.plus (sequenceByte w m) (2^64-255)) 1) 1 = countExtra w m := by
  have := sequenceByte.bound w m
  rw [countExtra, if_neg (by omega)]
  simp only [rv, add, sltu]
  split <;> split <;> omega

private theorem highBit (x : Nat) (small : x < 256) :
    rv.signedKey (rv.left x 56) < rv.signedKey 0 ↔ 128 ≤ x :=
  (show ∀ k : Fin 256, rv.signedKey (rv.left k.val 56) < rv.signedKey 0 ↔ 128 ≤ k.val by
    decide +kernel) ⟨x, small⟩

private theorem sizeStep (op : Alu) (t : Registers) :
    countSize op t 20 = op.plus (op.ltU (op.plus (t 26) (2^64-255)) 1) 1 := rfl

private theorem nextValues (op : Alu) (t : Registers) :
    countNext op t 20 = op.plus (t 11) (t 20) ∧ countNext op t 18 = op.minus (t 18) (t 20) :=
  ⟨rfl, rfl⟩

private theorem CountCode.readExtra (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Input domain w) (enough : modeIndex w m ≤ w 12)
    (wide : 128 ≤ sequenceByte w m) (keep : CountBase w m t)
    (first : t 26 = sequenceByte w m) (data : t 11 = w 11+(used w m+1))
    (left : t 18 = w 12-used w m-1) (size : t 20 = countExtra w m)
    (hit : Link.AtPC text domain s fuel (start+256) t (prepared w m)) :
    ∃ r, Counted w m r ∧ Link.AtPC text domain s (fuel+12) (start+139) r (prepared w m) := by
  have := h.range
  have index : modeIndex w m = used w m+1+countExtra w m := rfl
  have route := code.next rv t
  dsimp only at route
  rw [first, show rv.plus 0 255 = 255 from rfl] at route
  have next : Link.AtPC text domain s (fuel+4)
      (if sequenceByte w m ≠ 255 then start+385 else start+260) (countNext rv t) (prepared w m) := by
    apply hit.then_segment image (k := 4) (by decide)
    rw [route]
    split <;> exact Link.Reaches.tail _ _ _ _
  refine code.extended image h (t := countNext rv t) ?_ first data wide ?_ ?_ enough next
  · apply keep.keep
    intro i a b c d e
    simp only [countNext, put, b, c, d, ↓reduceIte]
  · rw [(nextValues rv t).1, data, size]
    simp only [rv, add]
    omega
  rw [(nextValues rv t).2, left, size, subExact (by omega) (by omega)]
  omega

private theorem CountCode.long (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Input domain w) (room : used w m < w 12)
    {a : Registers} (base : CountBase w m a) (first : a 26 = sequenceByte w m)
    (data : a 11 = w 11+(used w m+1)) (left : a 18 = w 12-used w m-1)
    (wide : 128 ≤ sequenceByte w m)
    (step : Link.AtPC text domain s fuel (start+252) a (prepared w m)) :
    if w 12 < modeIndex w m then
      ∃ r, Fixed w r ∧ Link.AtPC text domain s (fuel+16) (start+502) r (prepared w m)
    else ∃ r, Counted w m r ∧ Link.AtPC text domain s (fuel+16) (start+139) r (prepared w m) := by
  let b := countSize rv a
  have size : countSize rv a 20 = countExtra w m := by
    rw [sizeStep, first, extensionSize w m wide]
  have check := code.size rv a
  dsimp only at check
  rw [left, size] at check
  have keep : CountBase w m b := base.keep (by
    intro i i11 i12 i18 i20 i26
    simp only [b, countSize, put, i12, i20, ↓reduceIte])
  have index : modeIndex w m = used w m+1+countExtra w m := rfl
  split
  · rw [if_pos (by omega)] at check
    have bad := (step.then_tail image (by decide) check).weaken 12
    rw [show 12+(fuel+4) = fuel+16 by omega] at bad
    exact ⟨b, keep.toFixed, bad⟩
  rename_i enough
  rw [if_neg (by omega)] at check
  have progress := step.then_tail image (by decide) check
  exact code.readExtra image h (by omega) wide keep first data left size progress

private theorem startValues (op : Alu) (t : Registers) :
    countStart op t 11 = op.plus (t 9) 1 ∧ countStart op t 12 = op.left (t 26) 56 := ⟨rfl, rfl⟩

theorem CountCode.parse (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Input domain w) (room : used w m < w 12)
    (regs : HeadRegs w m t)
    (hit : Link.AtPC text domain s fuel (start+135) t (prepared w m)) :
    if w 12 < modeIndex w m then
      ∃ r, Fixed w r ∧ Link.AtPC text domain s (fuel+19) (start+502) r (prepared w m)
    else ∃ r, Counted w m r ∧ Link.AtPC text domain s (fuel+19) (start+139) r (prepared w m) := by
  have := h.range
  let a := countStart rv t
  have base : CountBase w m a :=
    ⟨(regs.toFixed.put (i := 12) (by decide) (by decide) _).put
      (i := 11) (by decide) (by decide) _, regs.state, regs.out, regs.limit, regs.count, regs.next⟩
  have data : a 11 = w 11+(used w m+1) := by
    unfold a
    rw [(startValues rv t).1, regs.next, ← Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  have branch := code.branch rv t
  dsimp only at branch
  simp only [(startValues rv t).2, regs.first,
    highBit _ (sequenceByte.bound _ _)] at branch
  by_cases wide : 128 ≤ sequenceByte w m
  case neg =>
    rw [if_neg wide] at branch
    have step := hit.then_tail image (by decide) branch
    have short := code.short rv a
    rw [data, show rv.plus (w 11+(used w m+1)) 0 = w 11+(used w m+1) from
      Nat.mod_eq_of_lt (by omega)] at short
    have reached := (step.then_tail image (by decide) short).weaken 15
    rw [show 15+(fuel+3+1) = fuel+19 by omega] at reached
    have index : modeIndex w m = used w m+1 := by rw [modeIndex, countExtra, if_pos (by omega)]
    rw [if_neg (by omega)]
    refine ⟨_, ⟨base.keep ?_, ?_, ?_, ?_⟩, reached⟩
    · intro i a b c d e
      exact if_neg d
    · rw [index]; rfl
    · rw [index, Nat.sub_add_eq]; exact regs.left
    rw [sequenceCount]
    rw [if_pos (by omega)]
    exact regs.first
  rw [if_pos wide] at branch
  have step := hit.then_tail image (by decide) branch
  exact code.long image h room base regs.first data regs.left wide step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
