import RegScript.CSource.Hash.VectorCode
import RegScript.CSource.Physical.Measured
import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Physical.Result

namespace RegScript.CSource.Physical.Vector
open ReleaseWords EffectSimulation
open ReleaseMachine (Host)
open VectorCode (Instruction)

variable {ctx : Invocation}

private structure Locals where
  width : Option Nat := none
  parts : Option (List Bytes) := none
  length : Option Nat := none
  out : Option Bytes := none

/-- A failed guard or call returns immediately. Read the initialized
prefix and its length in one action so the sum proof has access to
the bounds established by this particular rs_segment_list call. -/
private def eval (host : Host) (ord : Option Nat) (dst : Nat) :
    List Instruction → Locals → Step (Machine ctx) Unit
  | .hashFields :: .segmentList :: .total :: rest, s => do
    let (width,count) ← ReleaseHashFields.read codeByte.run
    let (parts,n) ← (measureList ord count).run
    eval host ord dst rest {s with width := some width, parts := some parts, length := some n}
  | .limitLength limit :: rest, s => do
    let some n := s.length | failure
    guard (n ≤ limit)
    eval host ord dst rest s
  | .debit :: rest, s => do
    let some n := s.length | failure
    let some parts := s.parts | failure
    (debit (Price.vector .word64 n parts.length)).run
    eval host ord dst rest s
  | .digest :: rest, s => do
    let some parts := s.parts | failure
    let out ← liftM (Digest.call host.context .sha256 parts)
    eval host ord dst rest {s with out := some out}
  | .increment :: rest, s => do
    (hashCount 1 0).run
    eval host ord dst rest s
  | .tally :: rest, s => do
    let some n := s.length | failure
    (hashCount 0 (Price.pad .word64 n)).run
    eval host ord dst rest s
  | [.write], s => do
    let some w := s.width | failure
    let some out := s.out | failure
    (write dst (out.take w)).run
  | _, _ => failure

def run (host : Host) (ord : Option Nat) (dst : Nat) : Step (Machine ctx) Unit :=
  let code := (Dispatch.lookup "hash_vector").bind (VectorCode.read true)
  eval host ord dst (code.get (by simp only [code,← VectorCode.program,VectorCode.packed_imported]; rfl)) {}

private def effects (host : Host) (ord : Option Nat) (dst : Nat) : ReleaseMachine.Op Unit := do
  let (w,count) ← ReleaseHashFields.read ReleaseMachine.codeByte
  let (parts,n) ← measuredList ord count
  guard (n ≤ 1024)
  ReleaseMachine.debit (Price.vector .word64 n parts.length)
  let out ← liftM (Digest.call host.context .sha256 parts)
  ReleaseMachine.hashCount 1 0
  ReleaseMachine.hashCount 0 (Price.pad .word64 n)
  ReleaseMachine.write dst (out.take w)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private theorem fields_correct :
    Refines (view (ctx := ctx)) (ReleaseHashFields.read codeByte.run)
      (ReleaseHashFields.read ReleaseMachine.codeByte) := by
  unfold ReleaseHashFields.read
  apply bindStep _ codeByte.correct; intro field
  dsimp only
  split
  · exact ret _ _
  apply bindStep _ codeByte.correct; intro count
  apply bindStep _ (require _ _); intro _
  exact ret _ _

private theorem run_effects (host : Host) (ord : Option Nat) (dst : Nat) :
    Refines (view (ctx := ctx)) (run host ord dst) (effects host ord dst) := by
  unfold run effects
  apply bindStep _ fields_correct; rintro ⟨w,count⟩
  apply bindStep _ (measureList ord count).correct; rintro ⟨parts,n⟩
  apply bindStep _ (require _ _); intro _
  apply bindStep _ (debit _).correct; intro _
  apply bindStep _ (lifted _ _); intro out
  apply bindStep _ (hashCount _ _).correct; intro _
  apply bindStep _ (hashCount _ _).correct; intro _
  exact (write _ _).correct

private theorem effects_eq (host : Host) (ord : Option Nat) (dst : Nat) :
    effects host ord dst = ReleaseMachine.hashVector true host ord dst := by
  simp only [effects,ReleaseMachine.hashVector,ReleaseEffects.choose_eq,ReleaseMachine.effects,
    HashVector.limits,ReleaseEffects.segmentList_eq,measuredList,measureParts,bind_assoc,pure_bind,↓reduceIte]
  apply bind_same; rintro ⟨w,count⟩
  apply bind_same; intro parts
  apply bind_same; intro _
  apply bind_same; intro _
  unfold HashExec.digestN
  cases Digest.call host.context .sha256 parts <;> rfl

theorem correct (host : Host) (ord : Option Nat) (dst : Nat) :
    Refines (view (ctx := ctx)) (run host ord dst) (ReleaseMachine.hashVector true host ord dst) := by
  rw [← effects_eq]
  exact run_effects host ord dst

/-- Echo the input prefix so the checks observe selector order and
truncation independently of the digest implementation. -/
private def checkVector (args expected : Bytes) (ticks : Nat) : Bool :=
  let host : Host := {
    program := []
    context := ⟨fun xs => (xs ++ List.replicate 32 0).take 32, id, id,
      fun _ _ _ _ => false, fun _ _ => none, 0, 0, 0⟩
    schnorr := fun _ _ _ _ => none }
  let start : ReleaseMachine.State := {code := args ++ [0x5c,0], remaining := ticks}
  match ReleaseMachine.hashVector false host none 0 start with
  | none => false
  | some (_,s) => s.registers ⟨0,by decide⟩ == expected && s.code == [0x5c,0] &&
      s.hashCalls == 1 && s.hashBlocks == 1 && s.remaining == 0

#guard checkVector [0x41,0x1a,0x1b] [10,11] 4
#guard checkVector [31,0] (List.replicate 32 0) 1
#guard checkVector [2,8,17,18,19,20,21,22,23,24] [1,2,3] 4

end RegScript.CSource.Physical.Vector
