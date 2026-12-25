import PushRun

/-! deque_store uses the same 16-byte save area as deque_push. Its
  return flag is the inverse of the rejected-size bit kept in s0. -/
namespace RegScript.RV64.SailProof.BankStore

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open PushOp

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM} {v w t : Registers}
  {start fuel pc pool row ptr len n first count arena lengths fwd i dest : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8}

structure Layout (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op w, runSegment code op 3 (start+9) w =
    let sp := op.plus (w 2) (2^64-16)
    .write 8 (op.plus sp 8) (w 1) <|
    .write 8 (op.plus sp 0) (w 8) <|
    .tail (address (start+12)) (put w 2 sp)
  pop : ∀ op w, runSegment code op 5 (start+51) w =
    let u := put w 10 (op.xor (w 8) 1)
    .read 8 (op.plus (w 2) 8) fun ra =>
    .read 8 (op.plus (w 2) 0) fun bank =>
      let t := put (put (put u 1 ra) 8 bank) 2 (op.plus (w 2) 16)
      dispatch code.length (jalrTarget ra 0) t (runSegment code op 0)

theorem Layout.save (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+9) w m)
    (stack : Stack domain v pc) (same : Preserved v w) :
    Frame domain v (put w 2 (base v)) pc (saved v m) ∧
      Link.AtPC text domain s (fuel+3) (start+12) (put w 2 (base v)) (saved v m) := by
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

theorem Layout.resume {ok : Bool} (layout : Layout (loadLinked text 0) start)
    (h : Frame domain v w pc m) (image : Link.Image text)
    (ready : Ready s w (SailProof.ptr (start+51))) (mem : Covers s m domain)
    (value : w 8 = (!ok).toNat) :
    ∃ t, Preserved v t ∧ t 10 = ok.toNat ∧ Link.AtPC text domain s 5 pc t m := by
  have := h.stack.top
  have := h.stack.fits 2
  let t := put (put (put (put w 10 ok.toNat) 1 (v 1)) 8 (v 8)) 2 (v 2)
  refine ⟨t, ?_, rfl, ?_⟩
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
  apply image.segment (by decide) ready mem
  rw [layout.pop, h.sp, value, show rv.xor (!ok).toNat 1 = ok.toNat by cases ok <;> rfl,
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 0 = base v from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.stack.mapped i (by omega) (by omega)) h.ra ?_
  refine Link.Reaches.load (fun i lo hi => h.stack.mapped i (by omega) (by omega)) h.bank ?_
  have ret : jalrTarget (v 1) 0 = address pc := by
    rw [h.stack.link, target_aligned (h.stack.link ▸ h.stack.fits 1) (by unfold address origin; omega)]
  dsimp only
  rw [ret, dispatch_zero,
    show rv.plus (base v) 16 = v 2 from (Nat.mod_eq_of_lt (by omega)).trans h.stack.top]
  exact Link.Reaches.tail _ _ _ _

theorem Layout.finish {ok : Bool} (layout : Layout (loadLinked text 0) start)
    (h : Frame domain v w pc m) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+51) w m) (value : w 8 = (!ok).toNat) :
    Batch.CallResult text domain s v pc m ok := by
  obtain ⟨_, steps, ready, mem⟩ := hit
  obtain ⟨t, held, bit, _, more, result⟩ := layout.resume h image ready mem value
  exact ⟨fuel+5, t, held, bit, _, steps.append more, result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankStore
