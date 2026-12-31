import RegScript.CSource.Public.Active
import RegScript.CSource.Reserve.Transaction
import RegScript.ScheduledActivePool

namespace RegScript.CSource.Public

/-- Resolve the reserve records before reading sibling paths. The same
decoder and original witnesses determine the admitted cost, the path
table and each scheduled or resident execution. -/
noncomputable def activeTransaction (env : ReleaseVerifier.Environment)
    (initial : FourHNative.Memory) (tx : Host.Tx) (inputs : List ReleasePool.Input)
    (block : Nat) : Option ReleasePool.Result := do
  let decode := ZstdTransport.native initial
  let (left, units) ← Reserve.admit decode tx inputs block
  let paths := Scheduled.presentedPaths decode tx inputs
  let verify : ReleasePool.Verify := fun t idx witness ticks =>
    activeScheduled env initial t idx witness (fun i => paths[i.val]?.join) ticks
  return ⟨left, ← ReleasePool.run verify tx 0 inputs units⟩

theorem active_transaction (env : ReleaseVerifier.Environment)
    (available : env.workspace.available) (initial : FourHNative.Memory) :
    activeTransaction env initial = Scheduled.activeTransaction := by
  funext tx inputs block
  simp only [activeTransaction, Scheduled.activeTransaction, Reserve.admit_eq,
    active_scheduled env available, ZstdTransport.native_eq,
    ZstdTransport.decode_eq, bind, Option.bind_assoc]
  rfl

end RegScript.CSource.Public
