import ZstdEntry

/-! Execute the in-range arm of z16_decode, including its imported
  memset. No volatile register or link survives the host call by assumption. -/
namespace RegScript.RV64.SailProof.ZstdOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w v t : Registers} {start decoder : Nat}

structure Arguments (v w : Registers) (start : Nat) : Prop where
  link : w 1 = address (start+30)
  sp : w 2 = stack v
  work : w 10 = v 10
  body : w 11 = v 11
  len : w 12 = v 12
  out : w 13 = stack v+8
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i

def request (v : Registers) (start : Nat) :=
  put (clearRegs rv (guardRegs rv v (stack v))) 1 (address (start+22))

private theorem request.dest (h : Entry domain v) :
    request v start 10 = stack v+16 := by
  have := h.top
  have := h.fits 2
  change rv.plus (rv.plus (stack v) 16) 0 = _
  rw [show rv.plus (stack v) 16 = stack v+16 from Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem restored (h : Entry domain v) (same : Restores (request v start) w) :
    w 2 = stack v ∧ w 9 = v 13 ∧ w 8 = v 14 ∧ w 18 = v 12 ∧ w 19 = v 10 ∧ w 20 = v 11 := by
  refine ⟨same 2 (by decide) rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [same _ (by decide) rfl]
    exact Nat.mod_eq_of_lt (h.fits _)

private theorem actual (h : Entry domain v) (same : Restores (request v start) w) :
    Arguments v (put (decodeRegs rv w) 1 (address (start+30))) start := by
  obtain ⟨sp, _, _, len, work, body⟩ := restored h same
  have := h.top
  have := h.fits 2
  refine ⟨rfl, sp, ?_, ?_, ?_, ?_, ?_⟩
  · change rv.plus (w 19) 0 = _
    rw [work]
    exact Nat.mod_eq_of_lt (h.fits 10)
  · change rv.plus (w 20) 0 = _
    rw [body]
    exact Nat.mod_eq_of_lt (h.fits 11)
  · change rv.plus (w 18) 0 = _
    rw [len]
    exact Nat.mod_eq_of_lt (h.fits 12)
  · change rv.plus (w 2) 8 = _
    rw [sp]
    exact Nat.mod_eq_of_lt (by omega)
  intro i quiet ne free
  have other : i ≠ 1 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧
      i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20 := by simp [slots] at free; simp [volatile] at quiet; omega
  simp only [decodeRegs, put, other, ↓reduceIte]
  rw [same _ other.1 quiet]
  simp only [request, clearRegs, guardRegs, put, other, ne, ↓reduceIte]

theorem EntryCode.invoke (code : EntryCode (loadLinked text 0) start decoder)
    (image : Link.Image text) (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Entry domain v) (small : v 14 ≤ 131072) {post : Cpu → Prop}
    (next : ∀ back w, Arguments v w start →
      Link.AtPC text domain back 8 decoder w (direct v m) → Link.ThroughFills text domain post back) :
    Link.ThroughFills text domain post s := by
  have hit := code.enter image entry ram h
  rw [if_pos small] at hit
  have setup := hit.then_tail image (by decide) (code.prepare _ _)
  have jump : Link.AtPC text domain s 20 49153 (request v start) (saved v m) :=
    setup.then_tail image (by decide) (Replay.direct_call code.clear _)
  have := h.top
  have := h.fits 2
  have dest := request.dest (start := start) h
  have byte : request v start 11 = 0 := rfl
  have len : request v start 12 = 176 := rfl
  have valid : Link.FillCall domain (request v start) (start+22) := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [dest, len]; omega
    rw [dest, len]
    exact fun k lo hi => h.mapped k (by omega) (by omega)
  apply Link.ThroughFills.call jump valid
  intro back w ready mem same
  rw [dest, byte, len] at mem
  obtain ⟨sp, base, size, _⟩ := restored h same
  have init : Link.AtPC text domain back 6 (start+28) (decodeRegs rv w) (direct v m) := by
    apply image.segment (v := decodeRegs rv w) (after := direct v m) (by decide) ready mem
    rw [code.init, sp, base, size,
      show rv.plus (stack v) 8 = stack v+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (stack v) 20 = stack v+20 from Nat.mod_eq_of_lt (by omega),
      show rv.low (v 14) = v 14 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
  exact next back _ (actual h same) (init.then_tail image (by decide) (Replay.direct_call code.call _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
