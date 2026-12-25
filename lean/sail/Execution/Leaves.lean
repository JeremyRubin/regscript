import Execution.Rules
import Execution.Branches
import RegScript.RV.Charge.Units

/-! Transfer successful runs of the named no-data-memory images. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions

noncomputable section

def Ends (t : Trace) := ∃ v, t = .ret v

private theorem both {p : Prop} [Decidable p] {a b : Trace} (left : Ends a) (right : Ends b) :
    Ends (if p then a else b) := by split <;> assumption

/-- Both branch outcomes must reach RET within the image's word count.
Transfer also applies to existing model proofs with tighter fuel bounds. -/
structure Leaf (bytes : List Nat) : Prop where
  total : ∀ m r, Ends (run m (load bytes 0) (load bytes 0).length 0 r)
  transfer : ∀ {s r fuel result}, Ready s r (ptr 0) → r 1 % 4 = 0 →
    (run rv (load bytes 0) fuel 0 r).matches [] result → Returns bytes fuel s r result

theorem Leaf.returns {bytes : List Nat} {s : Cpu} {r : Registers} (h : Leaf bytes)
    (entry : Ready s r (ptr 0)) (aligned : r 1 % 4 = 0) :
    ∃ v, run rv (load bytes 0) (load bytes 0).length 0 r = .ret v ∧
      Returns bytes (load bytes 0).length s r v := by
  obtain ⟨v, hv⟩ := h.total rv r
  refine ⟨v, hv, h.transfer entry aligned ?_⟩
  rw [hv]
  rfl

set_option maxRecDepth 16384

set_option maxHeartbeats 4000000

macro "checkLeaf " encoded:term : tactic => `(tactic| (
  constructor
  · intro m r
    repeat' first | exact ⟨_, rfl⟩ | apply both
  refine fun entry aligned ok => simulate $encoded (by decide +kernel) ?_ entry aligned ok
  repeat' first
    | exact True.intro
    | apply And.intro
    | exact ret_rule
    | (apply addi_rule; rfl)
    | (apply add_rule; rfl)
    | (apply srli_rule; rfl)
    | (apply slli_rule; rfl)
    | (apply mul_rule; rfl)
    | (apply sub_rule; rfl)
    | (apply andi_rule; rfl)
    | (apply and_rule; rfl)
    | (apply or_rule; rfl)
    | (apply srliw_rule; rfl)
    | (apply lui_rule; rfl)
    | (apply xori_rule; rfl)
    | (apply addiw_rule; rfl)
    | (apply sltu_rule; rfl)
    | (apply divu_rule; rfl)
    | (apply beq_rule; rfl)
    | (apply bltu_rule; rfl)
    | (apply bgeu_rule; rfl)))

theorem units_leaf : Leaf unitsBytes := by checkLeaf units_encodes
theorem blocks_leaf : Leaf blocksBytes := by checkLeaf blocks_encodes
theorem vectorWork_leaf : Leaf vectorWorkBytes := by checkLeaf vectorWork_encodes
theorem pathBlocks_leaf : Leaf pathBlocksBytes := by checkLeaf pathBlocks_encodes
theorem pathWork_leaf : Leaf pathWorkBytes := by checkLeaf pathWork_encodes
theorem declaredPathWork_leaf : Leaf declaredPathWorkBytes := by checkLeaf declaredPathWork_encodes
theorem chainWork_leaf : Leaf chainWorkBytes := by checkLeaf chainWork_encodes
theorem declaredChainWork_leaf : Leaf declaredChainWorkBytes := by checkLeaf declaredChainWork_encodes
theorem smaller_leaf : Leaf smallerBytes := by checkLeaf smaller_encodes
theorem floorLog2_leaf : Leaf floorLog2Bytes := by checkLeaf floorLog2_encodes

/-- No trace hypothesis. The result is the existing restricted-C units
expression for every input satisfying its arithmetic preconditions. -/
theorem units_returns {s : Cpu} {r : Registers} (entry : Ready s r (ptr 0))
    (aligned : r 1 % 4 = 0) (positive : 0 < r 11) (fits : r 10 + r 11 < 2^64) :
    Returns unitsBytes 4 s r (RestrictedC.unitsProgram.eval (r 10) (r 11)) := by
  have trace := RVCharge.call_units r positive fits
  have args : put (put r 10 (r 10)) 11 (r 11) = r := by
    funext j
    by_cases b : j = 11
    · subst j; rfl
    by_cases a : j = 10
    · subst j; rfl
    simp [put, a, b]
  rw [call, args] at trace
  exact units_leaf.transfer entry aligned trace

/-- Classify images for the proof inventory only. The execution and
termination proofs above do not rely on this classification. -/
private def noDataAccess (bytes : List Nat) : Bool :=
  (load bytes 0).all fun
    | .mk .lb .. | .mk .lh .. | .mk .lw .. | .mk .ld ..
    | .mk .lbu .. | .mk .lhu .. | .mk .lwu ..
    | .mk .sb .. | .mk .sh .. | .mk .sw .. | .mk .sd .. => false
    | _ => true

end

/- Follow the image inventory in SailImages, including new leaves. -/
open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `SailImages | throwError "missing SailImages"
  let proofs := env.constants.map₂.toList.map (·.2)
  let mut count := 0
  for decl in env.header.moduleData[idx.toNat]!.constants do
    if decl.isTheorem && decl.type.isAppOfArity ``RoundTrips 2 &&
        decl.type.getAppArgs[0]! == mkConst ``load then
      let bytes := decl.type.getAppArgs[1]!
      let required ← Elab.Command.liftTermElabM do
        Meta.isDefEq (mkApp (mkConst ``noDataAccess) bytes) (mkConst ``Bool.true)
      if required then
        let expected := mkApp (mkConst ``Leaf) bytes
        unless proofs.any (fun p => p.isTheorem && p.type == expected) do
          throwError "missing Sail execution for {bytes}"
        count := count + 1
  logInfo m!"Checked termination and Sail execution for {count} RV64 leaves"

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
