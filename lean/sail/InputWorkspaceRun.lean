import InputWorkspace

/-! Run rs_workspace_finish through return for a workspace without
  overflow or an external provider. The error word can be arbitrary. -/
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
      Link.AtPC text domain s (fuel+21) pc t (saved (w 2) w m) := by
  let sp := w 2-48
  let a := saved (w 2) w m
  let t := workspaceRegs rv w sp
  have := data.space
  have := data.away
  have := data.fits
  have := fits 2
  have top : sp+48 = w 2 := Nat.sub_add_cancel data.space
  have keep (k : Nat) (lo : w 10 ≤ k) (hi : k < w 10+4080) : a k = m k :=
    saved.keep (by omega) data.space
  have state : t 8 = w 10 := Nat.mod_eq_of_lt (fits 10)
  have mid : t 9 = w 10+2047 := Nat.mod_eq_of_lt (by omega)
  have first : Link.AtPC text domain s (fuel+10) (start+28) (put t 10 0) a := by
    have move : rv.plus (w 2) (2^64-48) = sp := by
      change (w 2+(2^64-48)) % 2^64 = w 2-48
      omega
    apply hit.then_segment image (by decide)
    rw [code.enter, move]
    dsimp only
    rw [show workspaceRegs rv w sp 9 = w 10+2047 from mid,
      show rv.plus (w 10+2047) 2025 = w 10+4072 from Nat.mod_eq_of_lt (by omega)]
    apply Link.Reaches.save (size := 48) (by omega) inside
    have none : readLE a 8 (w 10+4072) = 0 :=
      (read_same _ _ (fun k lo hi => keep k (by omega) (by omega))).trans data.overflow
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) none ?_
    rw [if_pos rfl]
    exact Link.Reaches.tail _ _ _ _
  let u := put (put t 10 0) 10 0
  have second : Link.AtPC text domain s (fuel+12) (start+33) u a := by
    apply first.then_segment image (k := 2) (by decide)
    rw [code.provider, show put t 10 0 8 = w 10 from state,
      show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt (fits 10)]
    have none : readLE a 8 (w 10) = 0 :=
      (read_same _ _ (fun k lo hi => keep k (by omega) (by omega))).trans data.external
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) none ?_
    rw [if_pos rfl]
    exact Link.Reaches.tail _ _ _ _
  let r := put (put u 10 (rv.signed 32 (readLE m 4 (w 10+4048)))) 10
    (workspaceOK m (w 10)).toNat
  have pop : Link.AtPC text domain s (fuel+14) (start+35) r a := by
    apply second.then_segment image (k := 2) (by decide)
    rw [code.status, show u 9 = w 10+2047 from mid,
      show rv.plus (w 10+2047) 2001 = w 10+4048 from Nat.mod_eq_of_lt (by omega)]
    have error : readLE a 4 (w 10+4048) = readLE m 4 (w 10+4048) :=
      read_same _ _ (fun k lo hi => keep k (by omega) (by omega))
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) error ?_
    rw [zeroTest]
    exact Link.Reaches.tail _ _ _ _
  apply code.pop.run image pop top (fits 2) link (by decide) (by decide) (by decide)
  · intro i quiet other free
    have ne : i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 := by simp [spills] at free; simp [volatile] at quiet; omega
    simp only [r, u, t, workspaceRegs, put, ne, other, ↓reduceIte]
  intro x mem
  have bound := inside x mem
  have words := Link.saved_words (size := 48) (base := sp) (m := m) fits inside (by decide)
  have mapped : Mapped domain 48 sp := data.frame
  exact ⟨bound, (show Mapped domain 8 (sp+x.2) from
    fun k lo hi => mapped k (by omega) (by omega)), words x mem⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
