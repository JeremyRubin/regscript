import WalkRuntimeFields

/-! Expose the two observable exits of preflight. Only a complete scan
  enters execution. Parse errors, invalid scans and markers return. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}
variable {lo hi : Compute.Byte}
variable {answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {caller : Registers} {total : Nat}
variable {batch : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {take cost : Nat} {plan : NanoBase.DirectorySpans.Plan}
variable {hdr : Compute.Header} {banks : List ReleaseDirectory.Bank} {used : Nat}
variable {implicitBank : Bool} {banksLeft offset cap codeWord cursor : Nat}
variable {workspace : Nat}
variable {action : Bool ⊕ ReleaseControl.Directory}

def scanDecision (dir : ReleaseControl.Directory) : Bool ⊕ ReleaseControl.Directory :=
  if classification dir = .complete then .inr dir else .inl (decide (classification dir = .marker))

def programDecision (program : List UInt8) : Bool ⊕ ReleaseControl.Directory :=
  match ReleaseDirectory.parse program with
  | none => .inl false
  | some (dir,_) => scanDecision dir

def Outcome (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site : Nat) (program : List UInt8) (origin addr : Nat)
    (bytes : List Nat) (action : Bool ⊕ ReleaseControl.Directory) :=
  ∃ steps t a, LocalWrites v a m ∧
    match action with
    | .inl ok => Link.AtPC text domain s steps pc t a ∧ Preserved caller t ∧ t 10 = ok.toNat
    | .inr dir => Link.AtPC text domain s steps (site+43) t a ∧ TableArgs domain v t ∧
        DequeFrame domain v t caller pc a ∧ t 10 = 1 ∧
        RuntimeDirectory domain v a program origin addr bytes dir ∧
        ∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir = some (.ready defs) →
          Recorded v 0 a defs

theorem Outcome.prior (out : Outcome text domain s v caller pc a site program origin addr bytes action)
    (change : LocalWrites v a m) : Outcome text domain s v caller pc m site program origin addr bytes action := by
  obtain ⟨_, _, _, later, result⟩ := out
  exact ⟨_, _, _, change.trans later, result⟩

theorem Scanned.outcome (scan : Scanned text domain s v w m site n dir)
    (endCode : DequeExit (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (frame : DequeFrame domain v w caller pc m)
    (small : n ≤ 255)
    (runtime : ∀ a, RowChanges v 0 n a (installed v m) →
      RuntimeDirectory domain v a program origin addr bytes dir) :
    Outcome text domain s v caller pc m site program origin addr bytes (scanDecision dir) := by
  rw [scanDecision]
  split
  · rename_i complete
    obtain ⟨_, _, _, hit, kept, changes, status, records⟩ := scan
    rw [complete] at hit status
    exact ⟨_, _, _, changes.localOnly args.state small, hit, args.after kept hit,
      frame.preflight args changes small kept, status, runtime _ changes, records⟩
  · rename_i early
    obtain ⟨_, _, _, abi, bit, hit, changes⟩ := scan.earlyReturn endCode image args frame small early
    refine ⟨_, _, _, changes.localOnly args.state small, hit, abi, ?_⟩
    rw [bit]
    cases classification dir <;> rfl

theorem FieldsScanned.outcome (out : FieldsScanned text domain s v w m site program origin addr bytes plan)
    (code : DirectoryCode text site addr bytes) (frame : DequeFrame domain v w caller pc m)
    (parsed : ReleaseLocations.parse program = some (plan,cost))
    (storage : BankStorage v m plan.banks plan.bankBytes) :
    Outcome text domain s v caller pc m site program origin addr bytes (programDecision program) := by
  rw [programDecision, planParse parsed]
  obtain ⟨_, _, kept, fields, rows, _, _, _, saved, args, bodies, main, data, scan⟩ := out
  have write := fields.localOnly.trans (bodies.localOnly.trans main.localOnly)
  have current := ((kept.frame frame).steady saved).keepSaved
    (fun k high => write k (by omega))
  have small := (NanoBase.DirectorySpans.facts (planParse parsed)).routines
  have masks := rows.returnMasks bodies main parsed
  have banks := storage.afterFields fields bodies main
  exact (scan.outcome code.exit code.field.image args current small (fun _ same =>
    data.runtime args same (NanoBase.DirectorySpans.facts (planParse parsed)) masks banks)).prior write

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
