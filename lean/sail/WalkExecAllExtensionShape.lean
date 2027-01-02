import WalkExecAllExtensionCases
import WalkExtendedRoute

/-! Classify the parsed instruction against its physical entry point.
  A packed selector is part of the instruction, even when its arguments
  end exactly at a routine boundary. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}

open Extensions

private def directHeader (b : UInt8) : Option Opcode → Bool
  | some .trim => b == 0x5f
  | some .loadPath => b == 0xcf
  | some .stream => decide (b.toNat/16 = 1 ∧ extended b ∧ Extended.destination b = 28)
  | some .join => decide (b.toNat/16 = 6 ∧ extended b ∧ Extended.destination b = 51)
  | some .txGet | some .tapBranch => false
  | _ => true

def ExtensionShape (b : UInt8) (args : Bytes) : Opcode → Prop
  | .trim => b = 0x5f
  | .loadPath => b = 0xcf
  | .stream => b.toNat/16 = 1 ∧ extended b ∧ Extended.destination b = 28
  | .join => b.toNat/16 = 6 ∧ extended b ∧ Extended.destination b = 51
  | .txGet => b.toNat/16 = 13 ∧ ∃ kind tail, args = kind::tail ∧ hi kind = 4
  | .tapBranch => b.toNat/16 = 11 ∧ ∃ tail, args = 0x32::tail
  | _ => True

theorem ExtensionShape.ofOpcode {op : Opcode} (selected : opcode b args = some op) :
    ExtensionShape b args op := by
  have valid : directHeader b (opcode b []) = true :=
    (show ∀ i : Fin 256, let h := UInt8.ofFin i
      directHeader h (opcode h []) = true by decide +kernel) b.toFin
  unfold opcode at selected valid
  split at selected
  · rename_i x eq
    rw [eq] at valid
    cases selected
    cases op <;> simp [directHeader, ExtensionShape] at valid ⊢ <;> exact valid
  split at selected
  · rename_i family
    cases args with
    | nil => contradiction
    | cons tag tail =>
      split at selected
      · rename_i eq
        change some tag = some (0x32 : UInt8) at eq
        cases Option.some.inj eq
        cases selected
        exact ⟨family,tail,rfl⟩
      contradiction
  split at selected
  · rename_i family
    cases args with
    | nil => contradiction
    | cons tag tail =>
      simp only [List.head?_cons] at selected
      split at selected
      · cases selected; trivial
      split at selected
      · rename_i row
        cases selected
        exact ⟨family, tag, tail, rfl, (show ∀ i : Fin 256, let t := UInt8.ofFin i
          t / 16 = 4 → hi t = 4 by decide +kernel) tag.toFin row⟩
      contradiction
  contradiction

theorem ExtensionShape.framed (e : Main) {op : Opcode} (selected : opcode b (args++rest) = some op)
    (read : op.frame (b.toNat%16) (args++rest) = some (.op args rest)) :
    opcode b args = some op := by
  have framed : Extensions.reader e.dir e.activation.definition 0 b (args++rest) =
      some (.ordinary (.op args rest)) := by simp [Extensions.reader,selected,read]
  exact (reader_matches_execution _ _ _ _ _ _ _ framed).trans selected

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
