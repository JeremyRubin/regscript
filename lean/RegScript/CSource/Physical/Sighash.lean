import RegScript.CSource.Physical.Lowering

namespace RegScript.CSource.Physical
open VM

/-- Both a cache hit and a successful callback forward the row in
the resulting machine. Failure skips the destination entirely. -/
def writeDigest (host : Sighash.HostDigest) (flag : UInt8) (dst : Nat) :
    Action ctx (do
      let prior ← ReleaseMachine.getCache
      let (digest,cache) ← liftM (Sighash.lookup host prior flag)
      ReleaseMachine.changeCache fun _ => cache
      ReleaseMachine.write dst (digest.val.take Sighash.program.width)) where
  run m := do
    let (i,cache) ← Sighash.locate host m.cache flag
    Machine.forward {m with cache} dst (.digest cache i) rfl
  correct m := by
    have get : ReleaseMachine.getCache (view m) = some (m.cache,view m) := rfl
    have liftLookup (x : Option (Sighash.Digest × Sighash.Cache)) :
        (liftM x : ReleaseMachine.Op _) (view m) = x.map (·,view m) := by cases x <;> rfl
    simp only [StateT.bind,bind,get,Option.bind_some,liftLookup,Sighash.lookup]
    cases found : Sighash.locate host m.cache flag with
    | none => rfl
    | some p =>
      obtain ⟨i,cache⟩ := p
      simp only [Option.map_some,Option.bind_some,Sighash.output]
      erw [Machine.forward_eq]
      exact (write dst (cache.slots i).val).correct {m with cache}

def sigHash (host : ReleaseMachine.Host) (ord : Option Nat) (offset dst : Nat) :
    Action ctx (ReleaseMachine.sigHash true host ord offset dst) := by
  unfold ReleaseMachine.sigHash
  normalizeOpcode
  apply bindAction codeByte
  intro operand
  apply bindAction (debit _)
  intro _
  apply bindAction (show Action ctx (get : ReleaseMachine.Op ReleaseMachine.State) from
    ⟨fun m => some (view m,m),fun _ => rfl⟩)
  intro st
  apply bindAction (liftAction _)
  intro flag
  apply bindAction (changeCache _)
  intro _
  exact writeDigest _ flag dst

end RegScript.CSource.Physical
