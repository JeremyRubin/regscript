import Zstd.Paged.ReplayPiece
import Zstd.Paged.MatchFragment

/-! Iterate the fragment correspondence, including an owner failure
    after any number of successful page crossings. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open ZstdMatch (pieceLength pagePieces copyPieces)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {m a bytes initial next : RAM}
  {pos n count dist len : Nat}

theorem run.replay (h : o.Layout domain) (hist : o.History m initial bytes pos)
    (visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc)
    (positive : 0 < dist) (prior : dist ≤ pos) (cap : pos+len ≤ o.size) :
    let result := run o m pos dist len
    let parts := pagePieces pos dist len
    let written := copyPieces ZstdCopy.copy bytes pos dist parts
    result.1 = (if Zstd.checkPieces o.slot pos dist parts then 1 else 0) ∧
      (result.1 = 1 → o.History result.2.1 initial written (pos+len) ∧
        o.stream bytes pos ++ result.2.2 = o.stream written (pos+len)) := by
  induction len using Nat.strongRecOn generalizing bytes m pos with
  | ind len ih =>
    dsimp only
    rw [run,pagePieces]
    by_cases nonempty : 0 < len
    · rw [dif_pos nonempty,dif_pos nonempty]
      dsimp only
      rw [Zstd.checkPieces,copyPieces]
      have test := installedOwner.test h hist (by omega) dist
      by_cases valid : Zstd.available o.slot pos dist
      · rw [if_pos (test.mpr valid),valid,Bool.true_and]
        obtain ⟨live,bound,room,source⟩ :=
          ZstdMatch.piece_bounds (p := pos) (d := dist) nonempty
        have frag := copied.fragment h hist.stored hist.atPos visit live (by omega) room dist
        obtain ⟨after,stream⟩ := copied.step h hist positive prior valid source frag
        let n := pieceLength pos dist len
        have later := ih (len-n) (by unfold n; omega) after (by omega) (by unfold n; omega)
        dsimp only at later ⊢
        rw [show pos+n+(len-n) = pos+len by unfold n; omega] at later
        refine ⟨later.1,fun ok => ⟨(later.2 ok).1,?_⟩⟩
        rw [← List.append_assoc,stream]
        exact (later.2 ok).2
      rw [if_neg (mt test.mp valid),Bool.eq_false_iff.mpr valid,Bool.false_and]
      exact ⟨rfl,fun bad => by contradiction⟩
    rw [dif_neg nonempty,dif_neg nonempty,show len = 0 by omega]
    exact ⟨rfl,fun _ => ⟨hist,List.append_nil _⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
