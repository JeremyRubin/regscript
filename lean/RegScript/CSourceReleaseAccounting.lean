import RegScript.CSourceReleaseVerifier
import RegScript.CSource.Physical.Accounting

namespace RegScript.CSource.ReleaseVerifier
open PooledEntry

/-- Every accepted pooled input conserves its caller's actual transaction
balance. The published spent field includes entry, directory and execution. -/
theorem pooled_receipt (env : Environment) (host : ReleaseMachine.Host) (auth : ReleasePublic.Auth)
    (finish : Bool) (items : List Bytes) (transmitted : Nat) (ticks : UInt32) (r : Receipt)
    (accepted : pooled env host auth finish items transmitted (some ticks) = ⟨true,r.remaining,r⟩) :
    r.remaining.toNat + r.spent.toNat = ticks.toNat := by
  unfold pooled ReleasePublic.pooledEntry at accepted
  cases found : ReleasePublic.unpack items (some transmitted) with
  | none => rw [found] at accepted; cases accepted
  | some input =>
    rw [found] at accepted
    obtain ⟨framed,_,initial,entry,done,_⟩ := (success_iff _ _ _ _).mp accepted
    have entered := (entry_arithmetic (ReleasePublic.decoded_bounded framed) entry).2.2
    exact (PhysicalBody.conserved (PhysicalSite.engine env.layoutScratch) env.order env.workspace env.scratch
      host input.decoded input.stream initial r (by have := ticks.toNat_lt; omega) done).trans entered

end RegScript.CSource.ReleaseVerifier
