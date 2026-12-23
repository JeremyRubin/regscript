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
  unfold run report at ran
  split at ran
  · cases ran
  · rename_i dir left h
    obtain ⟨paid,hp,_⟩ := paid_at initial left (ReleaseDirectory.admitted_marker h)
    rw [hp] at ran
    cases ran
    exact charged initial paid fits
  · simp only [stage] at ran
    split at ran
    · rename_i paid scan _ _
      split at ran
      · cases ran
        exact charged initial paid fits
      · cases ran
      · split at ran
        · cases ran
        · rename_i backing alloc
          simp only [BatchCursor.release_eq alloc,Report.receipt,bind,pure,Option.bind_some,
            Option.bind_assoc] at ran
          simp only [Option.bind_eq_some_iff] at ran
          obtain ⟨_,_,m,_,_,_,out⟩ := ran
          cases out
          exact charged initial m.balance fits
    · cases ran

end RegScript.CSource.PhysicalBody
