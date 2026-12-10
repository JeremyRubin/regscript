import RegScript.LookbackMeter

namespace RegScript.CSource.Lookback

theorem repeat_source :
    repeatSources = (r#"struct {
    uint32_t parent_end;
    uint32_t resume;
    uint32_t repeat_len;
    uint8_t outer_ordinal;
    uint16_t visits_left;
}"#, r#"static void enter_repeat(Machine *m, Reader *r, Frame *f, uint8_t *ordinal, uint8_t last_ordinal, uint32_t length, _Bool scan) {
    uint32_t end = (uint32_t)(r->pos + length);
    *f = (Frame){.parent_end = (uint32_t)r->bytes.len, .resume = end, .outer_ordinal = m->ordinal, .repeat_len = length, .visits_left = scan ? 1 : (uint16_t)last_ordinal + 1};
    if (!scan) {
        *ordinal = 0;
        m->in_loop = 1;
        m->ordinal = 0;
    }
    r->bytes.len = end;
}"#, r#"static _Bool next_repeat(Frame *f, uint8_t *ordinal, Machine *m, Reader *r) {
    if (!--f->visits_left)
        return 0;
    m->ordinal = ++*ordinal;
    r->pos = f->resume - f->repeat_len;
    return 1;
}"#) := rfl

structure WideFrame where
  parentEnd : UInt32
  resume : UInt32
  length : UInt32
  outerOrdinal : UInt8
  visits : UInt16
  deriving DecidableEq

def enterFrame (pos limit length : UInt32) (outer last : UInt8) (scan : Bool) : WideFrame :=
  ⟨limit, pos + length, length, outer, if scan then 1 else last.toUInt16 + 1⟩

def nextFrame (f : WideFrame) (ordinal : UInt8) : WideFrame × Option (UInt32 × UInt8) :=
  let next := {f with visits := f.visits - 1}
  (next, if next.visits = 0 then none else some (f.resume - f.length, ordinal + 1))

theorem enterFrame_exact (pos limit length : UInt32) (outer last : UInt8) (scan : Bool)
    (fits : pos.toNat + length.toNat ≤ limit.toNat) (cap : limit.toNat ≤ 4000000) :
    let active := enterFrame pos limit length outer last scan
    active.resume.toNat = pos.toNat + length.toNat ∧
      active.visits.toNat = (if scan then 1 else last.toNat + 1) := by
  have addExact : (pos + length).toNat = pos.toNat + length.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have lastBound := last.toNat_lt
  have visits : (last.toUInt16 + 1).toNat = last.toNat + 1 := by
    simp [UInt16.toNat_add, Nat.mod_eq_of_lt (show last.toNat + 1 < 2^16 by omega)]
  cases scan <;> simp [enterFrame, addExact, visits]

theorem nextFrame_last (f : WideFrame) (ordinal : UInt8) (last : f.visits = 1) :
    nextFrame f ordinal = ({f with visits := 0}, none) := by
  simp [nextFrame, last]

/-- The remaining visit count and ordinal still sum to the original
visit count. A continuing visit rewinds to the entry cursor at full
width, including bodies longer than one decoded frame. -/
theorem nextFrame_rewind (pos limit length : UInt32) (outer last ordinal : UInt8)
    (fits : pos.toNat + length.toNat ≤ limit.toNat) (cap : limit.toNat ≤ 4000000)
    (f : WideFrame) (frame : f = {enterFrame pos limit length outer last false with visits := f.visits})
    (visits : 1 < f.visits.toNat)
    (ordinalInvariant : ordinal.toNat + f.visits.toNat = last.toNat + 1) :
    ∃ next cursor nextOrdinal, nextFrame f ordinal = (next, some (cursor, nextOrdinal)) ∧
      cursor = pos ∧ nextOrdinal.toNat = ordinal.toNat + 1 ∧
      nextOrdinal.toNat + next.visits.toNat = last.toNat + 1 := by
  have preserved := congrArg WideFrame.resume frame
  have body := congrArg WideFrame.length frame
  change f.resume = pos + length at preserved
  change f.length = length at body
  have resume := (enterFrame_exact pos limit length outer last false fits cap).1
  change (pos + length).toNat = pos.toNat + length.toNat at resume
  have start : f.resume - f.length = pos := by
    have inside : length ≤ f.resume := by rw [UInt32.le_iff_toNat_le, preserved, resume]; omega
    apply UInt32.toNat_inj.mp
    rw [body, UInt32.toNat_sub_of_le _ _ inside, preserved, resume]
    omega
  have active : (1 : UInt16) ≤ f.visits := by rw [UInt16.le_iff_toNat_le]; exact Nat.le_of_lt visits
  have count := UInt16.toNat_sub_of_le f.visits 1 active
  change (f.visits - 1).toNat = f.visits.toNat - 1 at count
  have more : f.visits - 1 ≠ 0 := by
    intro stopped
    rw [stopped] at count
    change 0 = f.visits.toNat - 1 at count
    omega
  have lastBound := last.toNat_lt
  have nextOrd : (ordinal + 1).toNat = ordinal.toNat + 1 := by
    rw [UInt8.toNat_add]
    exact Nat.mod_eq_of_lt (by change ordinal.toNat + 1 < 256; omega)
  refine ⟨{f with visits := f.visits - 1}, pos, ordinal + 1, ?_, rfl, nextOrd, ?_⟩
  · simp [nextFrame, more, start]
  · change (ordinal + 1).toNat + (f.visits - 1).toNat = last.toNat + 1
    omega

end RegScript.CSource.Lookback
