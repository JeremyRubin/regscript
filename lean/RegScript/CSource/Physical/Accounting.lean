import RegScript.CSource.Physical.Body

namespace RegScript.CSource.PhysicalBody
open PooledEntry

private theorem charged (e : Receipt) (b : Charge.Funded e.remaining.toNat)
    (fits : e.remaining.toNat+e.spent.toNat < 2^32) :
    b.work.remaining.toNat+(e.spent+b.work.spent).toNat = e.remaining.toNat+e.spent.toNat := by
  have funds := b.total_eq
  rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]
  omega

theorem conserved (engine : Engine) (order : BatchCursor.Order) (workspace : DeclaredWorkspace.Workspace)
    (scratch : Driver.Scratch) (host : ReleaseMachine.Host) (program stream : Bytes) (initial r : Receipt)
    (fits : initial.remaining.toNat+initial.spent.toNat < 2^32)
    (ran : run engine order workspace scratch host program stream initial = some r) :
    r.remaining.toNat+r.spent.toNat = initial.remaining.toNat+initial.spent.toNat := by
  unfold run at ran
  split at ran
  · contradiction
  · unfold stage at ran
    simp only [bind,Option.bind_eq_some_iff] at ran
    obtain ⟨paid,_,scan,_,done⟩ := ran
    split at done
    · cases done
      exact charged initial paid fits
    · simp only [Option.bind_eq_some_iff] at done
      obtain ⟨_,_,m,_,_,_,out⟩ := done
      cases out
      exact charged initial m.balance fits
    · contradiction

end RegScript.CSource.PhysicalBody
