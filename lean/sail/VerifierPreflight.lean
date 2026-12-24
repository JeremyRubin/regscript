import VerifierPackedPolicy
import VerifierWalkIf
import WalkSpanReject
import WalkDescriptorScan

/-! The linked packed preflight step and both inlined scan loops. -/
namespace RegScript.RV64.SailProof

open Verifier

theorem walk_preflight : WalkBatch.Preflight.Code text rodata dataAddress walkStart :=
  ⟨⟨walk_headers, ⟨_, walk_scan⟩, ⟨_, _, _, _, walk_operands⟩,
    ⟨_, _, walk_constant⟩, ⟨_, _, _, _, _, walk_effect⟩,
    ⟨_, _, _, _, _, walk_policy⟩, ⟨_, walk_repeat⟩⟩,
    ⟨_, _, walk_if⟩, walk_continuations⟩

def mainScanSite : Nat := 883

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main_loop : WalkBatch.Preflight.MainLoop code mainScanSite walkStart := by
  constructor
  · exact ⟨by intro op w; rfl, by decide +kernel⟩
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main_scan : WalkBatch.Preflight.Main code mainScanSite walkStart :=
  ⟨main_loop, by intro op w; rfl⟩

def routineScanSite : Nat := 850

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem routine_measure : WalkBatch.Preflight.Measure code routineScanSite := by
  constructor
  · intro op w; rfl
  · exact ⟨by intro op w; rfl⟩
  · intro op w; rfl
  · exact ⟨by intro op w; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem routine_loop : WalkBatch.Preflight.RoutineLoop code routineScanSite walkStart := by
  constructor
  · exact ⟨by intro op w; rfl, by decide +kernel⟩
  · exact routine_measure
  · intro w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem routine_scan : WalkBatch.Preflight.RoutineCode code routineScanSite walkStart :=
  ⟨routine_loop, by intro op w; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem directory_loop : WalkBatch.Preflight.DirectoryLoop code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_preflight {domain : Nat → Prop} {v r : Registers} {s : Cpu} {m : RAM}
    {program : List UInt8} {dir : ReleaseControl.Directory} {fuel origin cost : Nat}
    (hit : Link.AtPC text domain s fuel (routineScanSite-31) r m)
    (args : WalkBatch.Preflight.TableArgs domain v r)
    (data : WalkBatch.Preflight.Loaded domain v m program origin dataAddress rodata dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    WalkBatch.Preflight.Scanned text domain s v r m routineScanSite dir.routines.length dir :=
  data.preflight args directory_loop routine_scan main_scan walk_preflight hit parsed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_exit : WalkBatch.Preflight.DequeExit code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main_span : WalkBatch.Preflight.MainSpan code routineScanSite 3198 := by
  constructor
  · decide +kernel
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem body_spans : WalkBatch.Preflight.BodySpans code routineScanSite 3198 := by
  constructor
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem span_preflight {domain : Nat → Prop} {v r : Registers} {s : Cpu} {m : RAM}
    {program : List UInt8} {plan : NanoBase.DirectorySpans.Plan} {origin cost : Nat}
    (input : WalkBatch.Preflight.AtBodies text domain s v r m routineScanSite
      program origin dataAddress rodata plan)
    (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    WalkBatch.Preflight.SpansScanned text domain s v r m routineScanSite
      program origin dataAddress rodata (ReleaseLocations.directory program plan) :=
  input.preflight verifier_image take_leaf body_spans main_span directory_loop routine_scan
    main_scan walk_preflight parsed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem span_reject {domain : Nat → Prop} {v r caller : Registers} {s : Cpu} {m : RAM}
    {sizes : List Nat} {fuel origin len pos pc : Nat}
    (args : WalkBatch.Preflight.TableArgs domain v r)
    (bounds : WalkBatch.Preflight.SpanBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (routineScanSite-66) r m)
    (frame : WalkBatch.Preflight.DequeFrame domain v r caller pc m)
    (count : r 19 = sizes.length) (small : sizes.length ≤ 255)
    (reader : WalkBatch.Preflight.ProgramReader v m origin pos len)
    (widths : WalkBatch.Preflight.Widths v m 0 sizes)
    (first : sizes.head? ≠ some 0) (bad : NanoBase.DirectorySpans.split len pos sizes = none) :
    ∃ steps t a, Link.AtPC text domain s steps pc t a ∧
      Preserved caller t ∧ t 10 = 0 ∧ WalkBatch.Preflight.SpanWrites v 0 a m :=
  body_spans.rejectReturn deque_exit verifier_image take_leaf args bounds hit frame
    count small reader widths first bad

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_calls : WalkBatch.Preflight.FieldCalls code routineScanSite 3228 3216 := by
  constructor
  · intro p first op w; cases p <;> cases first <;> rfl
  · intro p first; cases p <;> cases first <;> decide +kernel
  · intro p first w; cases p <;> cases first <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_tags : WalkBatch.Preflight.TagCode code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_extensions : WalkBatch.Preflight.ExtensionCode code routineScanSite := by
  constructor
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_masks : WalkBatch.Preflight.MaskCode code routineScanSite := by
  constructor
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_code : WalkBatch.Preflight.DescriptorCode text routineScanSite :=
  ⟨verifier_image, ⟨_, _, descriptor_calls, uleb_leaf, byte_leaf⟩,
    descriptor_tags, descriptor_extensions, descriptor_masks⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_loop : WalkBatch.Preflight.DescriptorLoop code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem directory_code : WalkBatch.Preflight.DirectoryCode text routineScanSite dataAddress rodata :=
  ⟨descriptor_code, descriptor_loop, deque_exit, ⟨_, take_leaf, body_spans, main_span⟩,
    directory_loop, ⟨_, routine_scan, main_scan, walk_preflight⟩⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
