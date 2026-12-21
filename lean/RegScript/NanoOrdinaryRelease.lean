import RegScript.Nano.Walk.Ordinary
import RegScript.ReleasePolicy

namespace RegScript.NanoBase.OrdinaryRow
open ReleaseMachine VM CSource

def opcode : Op → UInt8
  | .move => 21 | .size => 11 | .verify => 19 | .bytes k => k.code
  | .logic .equal => 2 | .logic .and => 8 | .logic .or => 9 | .logic .truth => 3 | .logic .not => 10

def arm : Op → CSource.ReleaseRoute.Arm
  | .move => .move | .size => .size | .verify => .unaryTruth | .bytes _ => .byteop
  | .logic .equal => .equal | .logic .and | .logic .or => .binaryTruth | .logic _ => .unaryTruth

theorem decoded (op : Op) : WalkOrdinary.decode (opcode op).toNat=some op := by
  cases op with
  | bytes k => cases k <;> rfl
  | logic k => cases k <;> rfl
  | _ => rfl

/-- The row circuit's tariff, result and admission predicate applied in
the release machine after it has read its one or two source rows. -/
def publish (op : Op) (dst : Nat) (x y : Bytes) : ReleaseMachine.Op Unit := do
  debit (cost op x y)
  if writes op then write dst (result op x y) else guard (valid op x)

def release (op : Op) (ords : List Nat) (dst : Nat) : ReleaseMachine.Op Unit := do
  let x ← input false ords
  let y ← if binary op then input false ords else pure []
  publish op dst x y

private theorem zero (k : ReleaseMachine.Op Unit) : (do debit 0;k)=k := by
  funext s
  change (debit 0 s).bind (fun q => k q.2)=k s
  simp [debit]

theorem release_eq (op : Op) (host : ReleaseMachine.Host) (ords : List Nat) (dst : Nat) :
    release op ords dst=runArm false host ords (opcode op) dst (arm op) := by
  cases op with
  | bytes k =>
    have known : runArm false host ords (opcode (.bytes k)) dst (arm (.bytes k))=bytesOp false ords dst k := by
      cases k <;> rfl
    rw [known]
    cases k <;> simp [release,publish,bytesOp,ReleaseEffects.choose,
      binary,cost,writes,result,CPolicyBytes.Kind.binary] <;> rfl
  | logic k =>
    cases k <;> simp [release,publish,opcode,arm,runArm,ReleaseEffects.choose,
      binary,cost,writes,result,LogicRow.binary,LogicRow.value] <;> rfl
  | move | size | verify =>
    simp [release,publish,opcode,arm,runArm,ReleaseEffects.choose,binary,cost,writes,result,valid,zero] <;> rfl

end RegScript.NanoBase.OrdinaryRow
