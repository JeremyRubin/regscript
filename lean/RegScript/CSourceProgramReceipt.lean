import RegScript.CSourceProgramSimulation

namespace RegScript.CSource.ProgramReceipt
open Native VM Wire MixedReceipt

/-- Run the unbounded physical do/while with the same workspace across all
headers and frame transitions. Preflight and execution share the input bytes. -/
noncomputable def execute (r : Resources σ) (ctx : Context) (program : Bytes) (m : Resident) :
    Option Resident :=
  let e := env r ctx program m.input
  let install := fun (n : Resident) => initial r program n.input n.remaining.toUInt32
  ExecutionProof.execute (ProgramSimulation.engine e install) r.scratch ctx program m

theorem execute_eq (r : Resources σ) (ctx : Context) (program stream : Bytes)
    (budget : UInt32) (scratch : Verify.Scratch) (resident : Dest.Resident r.layout r.memory)
    (size : program.length ≤ 4000000) (streamSize : stream.length ≤ 4000000)
    (sup : ProgramSimulation.Covered program)
    (faithful : ∀ site flag, (r.host ctx site flag).map Subtype.val = ctx.sighash site.toNat flag)
    (code : List Instr) (parsed : scan program = .program code) :
    let m := Verify.clearRegisters (scratch.start stream budget)
    Option.Rel (fun t vm => t.Valid ctx budget ∧ t.view = vm) (execute r ctx program m)
      (execCode ctx (.start program code) code m.view) := by
  dsimp only
  rw [Verify.clear_start]
  let m := Resident.initial stream budget scratch.lengths scratch.order scratch.payload scratch.digests
  let e := env r ctx program stream
  let install := fun (n : Resident) => initial r program n.input n.remaining.toUInt32
  have start : install m = initial r program stream budget := by simp [install, m, Resident.initial]
  apply ExecutionProof.execute_eq (ProgramSimulation.engine e install) r.scratch ctx program m budget code parsed size
  apply ProgramSimulation.simulation e install r.scratch m budget
  · rw [start]; exact start_ok r ctx program stream budget resident size streamSize
  · rw [start]; exact start_view ..
  · exact size
  · exact sup
  · exact faithful

/-- Only executable programs need opcode bodies. The public source scanner
already proves equality for every malformed envelope and upgrade marker. -/
def Covered (items : List Bytes) : Prop :=
  ∀ e, envelope items = some e → ∀ code, scan e.program = .program code → ProgramSimulation.Covered e.program

/-- Function equality for transaction witnesses in the statically checked
opcode domain, including programs containing nested IF and REPEAT. Both
sides return the acceptance bit and exact spent and remaining work. -/
theorem verifier_eq (resources : Resources σ) (scratch : Verify.Scratch) (bits : Nat)
    (abi : bits = 32 ∨ bits = 64) (resident : Dest.Resident resources.layout resources.memory) :
    (fun tx idx (w : Subtype Covered) =>
      let r := {resources with host := digest, abi := if bits = 32 then .word32 else .word64}
      Verify.run (VerifiedPasses.walks r.scratch (execute r)) scratch bits (fun _ => true)
        (Verify.transactionAuth tx idx) w.val true) =
    (fun tx idx (w : Subtype Covered) =>
      Receipt.ofLeaf (571 + Host.witnessSize w.val) (Host.checkInput tx idx w.val)) := by
  let r : Resources σ := {resources with host := digest, abi := if bits = 32 then .word32 else .word64}
  funext tx idx w
  apply VerifiedPasses.checkInput_eq r.scratch (execute r) scratch bits abi _ tx idx w.val (by simp)
  intro e ctx admitted code parsed
  obtain ⟨same, cap⟩ := Verify.admitted admitted
  rw [same] at cap
  apply execute_eq r ctx e.program e.stream _ scratch resident (Nat.le_trans e.program_le_size cap)
    (Nat.le_trans (stream_le_size e) cap) (w.property e (envelope_eq_some.mpr same) code parsed) _ code parsed
  intro site flag
  change (digest ctx site flag).map Subtype.val = _
  cases h : ctx.sighash site.toNat flag with
  | none => simp [digest, h]
  | some v => simp [digest, h, digest_size admitted h]

end RegScript.CSource.ProgramReceipt
