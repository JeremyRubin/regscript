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
the bounds established by this particular rs_segments call. -/
private def eval (host : Host) (ord : Option Nat) (dst : Nat) :
    List Instruction → Locals → Step (Machine ctx) Unit
  | .readWidth :: rest, s => do
    let w ← codeByte.run
    eval host ord dst rest {s with width := some w.toNat}
  | .rejectWidth n :: rest, s => do
    let some w := s.width | failure
    guard (w ≠ n)
    eval host ord dst rest s
  | .limitWidth n :: rest, s => do
    let some w := s.width | failure
    guard (w ≤ n)
    eval host ord dst rest s
  | .segments :: .total :: rest, s => do
    let (parts,n) ← (measured ord).run
    eval host ord dst rest {s with parts := some parts, length := some n}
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
  let code := (Dispatch.lookup "hash_vector").bind (VectorCode.read false)
  eval host ord dst (code.get (by simp only [code,← VectorCode.program,VectorCode.imported]; rfl)) {}

private def effects (host : Host) (ord : Option Nat) (dst : Nat) : ReleaseMachine.Op Unit := do
  let w := (← ReleaseMachine.codeByte).toNat
  guard (w ≠ 0)
  guard (w ≤ 32)
  let (parts,n) ← measuredSegments ord
  guard (n ≤ 1024)
  ReleaseMachine.debit (Price.vector .word64 n parts.length)
  let out ← liftM (Digest.call host.context .sha256 parts)
  ReleaseMachine.hashCount 1 0
  ReleaseMachine.hashCount 0 (Price.pad .word64 n)
  ReleaseMachine.write dst (out.take w)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private theorem run_effects (host : Host) (ord : Option Nat) (dst : Nat) :
    Refines (view (ctx := ctx)) (run host ord dst) (effects host ord dst) := by
  unfold run effects
  apply bindStep _ codeByte.correct; intro w
  apply bindStep _ (require _ _); intro _
  apply bindStep _ (require _ _); intro _
  apply bindStep _ (measured ord).correct; rintro ⟨parts,n⟩
  apply bindStep _ (require _ _); intro _
  apply bindStep _ (debit _).correct; intro _
  apply bindStep _ (lifted _ _); intro out
  apply bindStep _ (hashCount _ _).correct; intro _
  apply bindStep _ (hashCount _ _).correct; intro _
  exact (write _ _).correct

private theorem effects_eq (host : Host) (ord : Option Nat) (dst : Nat) :
    effects host ord dst = ReleaseMachine.hashVector true host ord dst := by
  simp only [effects,ReleaseMachine.hashVector,ReleaseEffects.choose_eq,ReleaseMachine.effects,
    HashVector.limits,ReleaseEffects.segments_eq,measuredSegments,bind_assoc,pure_bind,↓reduceIte]
  apply bind_same
  intro w
  by_cases ok : 1 ≤ w.toNat ∧ w.toNat ≤ 32
  · simp only [guard,if_pos ok,if_pos (by omega : w.toNat ≠ 0),if_pos ok.2,pure_bind]
    apply bind_same; intro parts
    apply bind_same; intro _
    apply bind_same; intro _
    unfold HashExec.digestN
    cases Digest.call host.context .sha256 parts <;> rfl
  · by_cases zero : w.toNat = 0
    · simp [guard,zero,failure]; rfl
    · have large : ¬w.toNat ≤ 32 := by omega
      simp [guard,zero,large,failure]; rfl

theorem correct (host : Host) (ord : Option Nat) (dst : Nat) :
    Refines (view (ctx := ctx)) (run host ord dst) (ReleaseMachine.hashVector true host ord dst) := by
  rw [← effects_eq]
  exact run_effects host ord dst

end RegScript.CSource.Physical.Vector
