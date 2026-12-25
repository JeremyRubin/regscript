import PolicyDataPush

/-! deque_push saves the return address and bank-row register only
  after validating the bank id. Its epilogue returns the flag in a1. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {v w t : Registers} {push fuel pc : Nat}

def base (v : Registers) := v 2-16

def saved (v : Registers) (m : RAM) :=
  storeLE (storeLE m 8 (base v+8) (v 1)) 8 (base v) (v 8)

theorem saved.keep {i : Nat} (room : 16 ≤ v 2) (away : i < base v ∨ v 2 ≤ i) :
    saved v m i = m i := by
  unfold saved base
  unfold base at away
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 16 ≤ v 2
  mapped : Mapped domain 16 (base v)

theorem Stack.top (h : Stack domain v pc) : base v+16 = v 2 := Nat.sub_add_cancel h.room

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = base v
  fixed : ∀ i, volatile i = false → i ≠ 1 → i ≠ 2 → i ≠ 8 → w i = v i
  ra : readLE m 8 (base v+8) = v 1
  bank : readLE m 8 (base v) = v 8

theorem Frame.write (h : Frame domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i = 8) :
    Frame domain v (put w i x) pc m := by
  refine ⟨h.stack, ?_, ?_, h.ra, h.bank⟩
  · have ne : 2 ≠ i := by rintro rfl; contradiction
    exact (if_neg ne).trans h.sp
  intro j quiet ra sp old
  have ne : j ≠ i := by rintro rfl; simp [quiet, old] at ok
  exact (if_neg ne).trans (h.fixed j quiet ra sp old)

theorem Frame.keep (h : Frame domain v w pc m) (kept : Preserved w t)
    (same : ∀ k, base v ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a := by
  have := h.stack.top
  exact ⟨h.stack, (kept 2 rfl).trans h.sp,
    fun i q ra sp old => (kept i q).trans (h.fixed i q ra sp old),
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans h.ra,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans h.bank⟩

structure Layout (code : List Insn) (push : Nat) : Prop where
  enter : ∀ op w, runSegment code op 3 (push+2) w =
    let sp := op.plus (w 2) (2^64-16)
    .write 8 (op.plus sp 8) (w 1) <|
    .write 8 (op.plus sp 0) (w 8) <|
    .tail (address (push+5)) (put w 2 sp)
  pop : ∀ op w, runSegment code op 5 (push+79) w =
    .read 8 (op.plus (w 2) 8) fun ra =>
    .read 8 (op.plus (w 2) 0) fun bank =>
      let t := put (put (put w 1 ra) 8 bank) 2 (op.plus (w 2) 16)
      dispatch code.length (jalrTarget ra 0) (put t 10 (op.plus (w 11) 0)) (runSegment code op 0)

theorem Layout.save (layout : Layout (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (push+2) w m)
    (stack : Stack domain v pc) (same : Preserved v w) :
    Frame domain v (put w 2 (base v)) pc (saved v m) ∧
      Link.AtPC text domain s (fuel+3) (push+5) (put w 2 (base v)) (saved v m) := by
  have := stack.fits 2
  have := stack.top
  refine ⟨⟨stack, rfl, fun i q _ sp _ => (if_neg sp).trans (same i q), ?_, ?_⟩, ?_⟩
  · unfold saved
    refine (read_same _ _ (fun k lo hi => store_outside _ _ _ _ k (by omega))).trans ?_
    exact read_store _ _ _ _ (stack.fits 1)
  · exact read_store _ _ _ _ (stack.fits 8)
  have sp : rv.plus (w 2) (2^64-16) = base v := by
    rw [same 2 rfl]; simp only [rv, add]; omega
  apply hit.then_segment image (by decide)
  rw [layout.enter]
  dsimp only
  rw [sp, same 1 rfl, same 8 rfl,
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 0 = base v from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))

theorem Frame.finish {ok : Bool} (h : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (push+79) w m) (value : w 11 = ok.toNat) :
    ∃ t, Preserved v t ∧ t 10 = ok.toNat ∧ Link.AtPC text domain s (fuel+5) pc t m := by
  have := h.stack.top
  have := h.stack.fits 2
  let t := put (put (put w 1 (v 1)) 8 (v 8)) 2 (v 2)
  refine ⟨put t 10 ok.toNat, ?_, rfl, ?_⟩
  · intro i quiet
    have a : i ≠ 10 := by rintro rfl; contradiction
    by_cases b : i = 1
    · subst i; rfl
    by_cases c : i = 2
    · subst i; rfl
    by_cases d : i = 8
    · subst i; rfl
    simp only [t, put, a, b, c, d, ↓reduceIte]
    exact h.fixed i quiet b c d
  apply hit.then_segment image (by decide)
  rw [layout.pop, h.sp,
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 0 = base v from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.stack.mapped i (by omega) (by omega)) h.ra ?_
  refine Link.Reaches.load (fun i lo hi => h.stack.mapped i (by omega) (by omega)) h.bank ?_
  have ret : jalrTarget (v 1) 0 = address pc := by
    rw [h.stack.link, target_aligned (h.stack.link ▸ h.stack.fits 1) (by unfold address origin; omega)]
  dsimp only
  rw [ret, dispatch_zero, value,
    show rv.plus (base v) 16 = v 2 from (Nat.mod_eq_of_lt (by omega)).trans h.stack.top,
    show rv.plus ok.toNat 0 = ok.toNat by cases ok <;> rfl]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
