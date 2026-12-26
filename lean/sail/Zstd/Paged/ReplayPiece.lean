import Zstd.Paged.ReplayMatch

/-! The source-availability guard is a read from the installed owner.
    A successful piece extends the buffer, position and visitor stream
    by one period copy. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open ZstdMatch (pieceLength pagePieces copyPieces)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {m a bytes initial next : RAM}
  {pos n count dist len : Nat}

theorem installedOwner.test (h : o.Layout domain) (hist : o.History m initial bytes pos)
    (live : pos < o.size) (dist : Nat) :
    installedOwner o m pos dist = (pos-dist)/2048 ↔ Zstd.available o.slot pos dist :=
  ((hist.owners.install h hist.atPos live).available dist).symm

theorem copied.step (h : o.Layout domain) (hist : o.History m initial bytes pos)
    (positive : 0 < dist) (prior : dist ≤ pos) (available : Zstd.available o.slot pos dist)
    (source : (pos-dist)%2048+n ≤ 2048)
    (frag : Fragment domain o (copied o m pos dist n) pos n) :
    let next := ZstdCopy.copy bytes pos dist n
    let a := copied o m pos dist n
    o.History (o.after a pos n) initial next (pos+n) ∧
      o.stream bytes pos ++ deliveries o a pos n = o.stream next (pos+n) := by
  have live : pos < o.size := by have := frag.live; have := frag.size; omega
  have buf := copied.buffer h hist.buffer live positive prior available frag.room source
  refine ⟨frag.history (copied.owners h hist live frag.room dist) buf,frag.stream buf ?_⟩
  intro i hi
  rw [ZstdCopy.copy_eq bytes pos dist n positive prior,
    FourHNative.copy_effect bytes pos dist n positive]
  change bytes i = if pos ≤ i ∧ i < pos+n then _ else bytes i
  rw [if_neg (by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
