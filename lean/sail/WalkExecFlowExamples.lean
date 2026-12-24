import WalkExecFlowBytes

/-! Concrete traces for resident MOVEs across control boundaries.
  Costs and dispatch counts below cover main execution after preflight. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.FlowExamples

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

def blank : Register → Bytes := fun _ => []
def banks := ReleaseInterpreter.initialBanks []

/-- The zero directory byte selects a main with the implicit bank.
    Require the scan and the funded preflight to reach this exact main. -/
def checked (main : Bytes) : Bool :=
  let wire := 0::main
  match programDecision wire with
  | .inl _ => false
  | .inr dir =>
    decide (wire.length ≤ 4000000 ∧ dir.main = main ∧ dir.banks = [] ∧
      preflightDecision wire ⟨0,128⟩ = .inr dir) && flowBytes 1 main.length 0 0 main

def repeatMain : Bytes := [0x50,1,6, 0xb1,0x15,0, 0xb0,0x15,0x17, 0x52,1]

def files : Nat → Register → Bytes
  | 0 => blank
  | i+1 => copyFile (copyFile (files i) 0xb1 (files i 0)) 0xb0 [7]

def fee (i : Nat) := 1 + VM.units (files i 0).length + 2

private theorem visit (i : Nat) :
    Flow 1 banks [i] 0 (files i) [0xb1,0x15,0, 0xb0,0x15,0x17]
      (some ⟨files (i+1), fee i, 2⟩) := by
  have fit : (files i 0).length ≤ 520 := by
    cases i with
    | zero => decide
    | succ => exact show 1 ≤ 520 by decide
  refine .copy (xs := files i 0) (out := some ⟨files (i+1),2,1⟩)
    rfl (by decide) (.register (by decide) rfl fit) ?_
  refine .copy (out := some ⟨files (i+1),0,0⟩) rfl (by decide)
    (.literal (by decide) (by decide)) ?_
  exact .metered .nil

/-- Copy r0 to r1 before writing seven to r0. Visit zero copies an
    empty cell. Visit one sees the previous write and VERIFY passes. -/
theorem previousVisit :
    checked repeatMain = true ∧
    Flow 1 banks [] 0 blank repeatMain (some ⟨files 2,11,6⟩) ∧
    files 1 1 = [] ∧ files 2 1 = [7] ∧ fee 0 = 3 ∧ fee 1 = 4 ∧
    (∀ r, (files 2 r).length ≤ 1) := by
  refine ⟨by decide +kernel, ?_, rfl, rfl, rfl, rfl, by decide +kernel⟩
  refine .loop (files := files) (fees := fee) (dispatches := fun _ => 2)
    (x := ⟨1,6,[0xb1,0x15,0, 0xb0,0x15,0x17, 0x52,1]⟩)
    (out := some ⟨files 2,2,1⟩) (by decide) rfl (by decide) (fun i _ => visit i) ?_
  refine .verify (fee := 1) (out := some ⟨files 2,0,0⟩) rfl ?_
  exact .metered .nil

def conditionalMain : Bytes :=
  [0x53,0x11,3,3, 0xbe,0x15,0x19, 0xbe,0x15,0x10, 0x52,14]

/-- The true arm writes nine to r14. Executing the other arm or
    discarding the update would make the following VERIFY fail. -/
theorem selectedArm :
    let final := copyFile blank 0xbe [9]
    checked conditionalMain = true ∧
    Flow 1 banks [] 0 blank conditionalMain (some ⟨final,5,3⟩) ∧
    final 14 = [9] ∧ (∀ r, (final r).length ≤ 1) := by
  intro final
  refine ⟨by decide +kernel, ?_, rfl, by unfold final; decide +kernel⟩
  refine .branch (x := ⟨3,3,[0xbe,0x15,0x19, 0xbe,0x15,0x10, 0x52,14]⟩)
    (yes := true) (next := final) (cost := 2) (ticks := 1)
    (out := some ⟨final,2,1⟩) (by decide) (branchPrefix.read rfl) rfl ?_ ?_
  · refine .copy (out := some ⟨final,0,0⟩) rfl (by decide)
      (.literal (by decide) (by decide)) ?_
    exact .metered .nil
  refine .verify (fee := 1) (out := some ⟨final,0,0⟩) (by unfold final; decide +kernel) ?_
  exact .metered .nil

/-- Writing a single zero byte succeeds. VERIFY rejects that value
    even though both instructions passed preflight. -/
theorem failedAfterWrite :
    let final := copyFile blank 0xb2 [0]
    let main : Bytes := [0xb2,0x15,0x10,0x52,2]
    checked main = true ∧
    Flow 1 banks [] 0 blank [0xb2,0x15,0x10] (some ⟨final,2,1⟩) ∧
    final 2 = [0] ∧ (∀ r, (final r).length ≤ 1) ∧ Flow 1 banks [] 0 blank main none := by
  intro final main
  refine ⟨by decide +kernel, ?_, rfl, by unfold final; decide +kernel, ?_⟩
  · refine .copy (out := some ⟨final,0,0⟩) rfl (by decide)
      (.literal (by decide) (by decide)) ?_
    exact .metered .nil
  refine .copy (out := none) rfl (by decide) (.literal (by decide) (by decide)) ?_
  exact .rejected (.verifyFailed rfl)

def ordinalFile : Nat → Register → Bytes
  | 0 => blank
  | i+1 => copyFile (ordinalFile i) 0xb0 [i.toUInt8]

/-- Visit zero writes a zero byte. Visit one overwrites it with one.
    VERIFY reads the register after the loop has deactivated. -/
theorem savedOrdinal :
    let main : Bytes := [0x50,1,3,0xb0,0x15,0x30,0x52,0]
    checked main = true ∧
    Flow 1 banks [] 0 blank main (some ⟨ordinalFile 2,8,4⟩) ∧
    ordinalFile 1 0 = [0] ∧ ordinalFile 2 0 = [1] := by
  intro main
  refine ⟨by decide +kernel, ?_, rfl, rfl⟩
  refine .loop (files := ordinalFile) (fees := fun _ => 2) (dispatches := fun _ => 1)
    (x := ⟨1,3,[0xb0,0x15,0x30,0x52,0]⟩) (out := some ⟨ordinalFile 2,2,1⟩)
    (by decide) rfl (by decide) ?_ ?_
  · intro i _
    change Flow 1 banks [i] 0 (ordinalFile i) [0xb0,0x15,0x30] (some ⟨ordinalFile (i+1),2,1⟩)
    have cost : 1+VM.units [i.toUInt8].length = 2 := by rw [List.length_singleton]; rfl
    rw [← show flowCharge (1+VM.units [i.toUInt8].length) 1 (some ⟨ordinalFile (i+1),0,0⟩) =
      some ⟨ordinalFile (i+1),2,1⟩ by rw [cost]; rfl]
    refine Flow.copy (ids := [i]) (b := 0xb0) (sel := 0x30) (xs := [i.toUInt8])
      (out := some ⟨ordinalFile (i+1),0,0⟩) rfl (by decide) (.ordinal (i := i) rfl rfl) ?_
    exact .metered .nil
  refine .verify (fee := 1) (out := some ⟨ordinalFile 2,0,0⟩) rfl ?_
  exact .metered .nil

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.FlowExamples
