import InputWorkspace

/-! Run rs_workspace_finish through return for a workspace without
  an external provider. The error word can be arbitrary. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}

private theorem zeroTest (x : Nat) :
    rv.ltU (rv.signed 32 x) 1 = (decide (x = 0)).toNat := by
  change sltu (sx 32 x) 1 = _
  unfold sx sltu
  by_cases eq : x = 0
  · subst x; rfl
  rw [if_neg (by split <;> omega), decide_eq_false eq]
  rfl

theorem WorkspaceCode.run (code : WorkspaceCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (data : Resident domain (w 2) (w 10) m) (fits : ∀ i, w i < 2^64)
    (link : w 1 = address pc) :
    ∃ t, Preserved w t ∧ t 10 = (workspaceOK m (w 10)).toNat ∧
      Link.AtPC text domain s (fuel+13) pc t (saved (w 2) w m) := by
  let sp := w 2-16
  let a := saved (w 2) w m
  let t := workspaceRegs rv w sp
  have := data.space
  have := data.away
  have := data.fits
  have := fits 2
  have top : sp+16 = w 2 := Nat.sub_add_cancel data.space
  have keep (k : Nat) (lo : w 10 ≤ k) (hi : k < w 10+3080) : a k = m k :=
    saved.keep (by omega) data.space
  have state : t 8 = w 10 := Nat.mod_eq_of_lt (fits 10)
  let u := put t 10 0
  have first : Link.AtPC text domain s (fuel+6) (start+9) u a := by
    have move : rv.plus (w 2) (2^64-16) = sp := by
      change (w 2+(2^64-16)) % 2^64 = w 2-16
      omega
    apply hit.then_segment image (by decide)
    rw [code.enter, move]
    dsimp only
    rw [show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt (fits 10)]
    apply Link.Reaches.save (size := 16) (by omega) inside
    have none : readLE a 8 (w 10) = 0 :=
      (read_same _ _ (fun k lo hi => keep k (by omega) (by omega))).trans data.external
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) none ?_
    rw [if_pos rfl]
    exact Link.Reaches.tail _ _ _ _
  let r := put (put (put u 10 (w 10+2047)) 10 (rv.signed 32 (readLE m 4 (w 10+3068)))) 10
    (workspaceOK m (w 10)).toNat
  have pop : Link.AtPC text domain s (fuel+9) (start+12) r a := by
    apply first.then_segment image (k := 3) (by decide)
    rw [code.status]
    dsimp only
    rw [show u 8 = w 10 from state,
      show rv.plus (w 10) 2047 = w 10+2047 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (w 10+2047) 1021 = w 10+3068 from Nat.mod_eq_of_lt (by omega)]
    have error : readLE a 4 (w 10+3068) = readLE m 4 (w 10+3068) :=
      read_same _ _ (fun k lo hi => keep k (by omega) (by omega))
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) error ?_
    rw [zeroTest]
    exact Link.Reaches.tail _ _ _ _
  apply code.pop.run image pop top (fits 2) link (by decide) (by decide) (by decide)
  · intro i quiet other free
    have ne : i ≠ 8 ∧ i ≠ 10 := by simp [spills] at free; simp [volatile] at quiet; omega
    simp only [r, u, t, workspaceRegs, put, ne, other, ↓reduceIte]
  intro x mem
  have bound := inside x mem
  have words := Link.saved_words (size := 16) (base := sp) (m := m) fits inside (by decide)
  have mapped : Mapped domain 16 sp := data.frame
  exact ⟨bound, (show Mapped domain 8 (sp+x.2) from
    fun k lo hi => mapped k (by omega) (by omega)), words x mem⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
