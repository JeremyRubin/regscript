import WalkExecBody
import WalkExecArgInputs

/-! Recover the exact callee bytes and the caller's unread suffix.
  A single-record BATCH consumes its terminator during the pop.
  Both direct call forms resume without this extra byte. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count first len : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {l : Site} {live peak : RoutineDepth.Frames}
variable {w t r u : Registers} {a : RAM} {kind : UInt8} {bs : List UInt8}
  {policy take fuel : Nat}
variable {x : UInt8} {length pos : Nat}
variable {wire rest : List UInt8} {cost i : Nat} {dir : ReleaseControl.Directory}

theorem calleeReader.unread (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (body : (dir.starts.2.zip dir.routines)[i]? = some (first,wire)) :
    (calleeReader cur first wire.length).rest program = wire := by
  rw [← ReleaseLocations.parse_eq] at parsed
  obtain ⟨⟨plan, fee⟩, ok, eq⟩ := Option.map_eq_some_iff.mp parsed
  cases eq
  obtain ⟨startAt, span⟩ := List.getElem?_zip_eq_some.mp body
  rw [ReleaseLocations.routine_lookup] at span
  obtain ⟨range, inside, raw⟩ := Option.map_eq_some_iff.mp span
  change (program.drop range.start).take range.size = wire at raw
  change (plan.routines.map (·.start))[i]? = some first at startAt
  rw [List.getElem?_map, inside, Option.map_some] at startAt
  have valid := ReleaseLocations.parse_valid ok
  change ((program.drop first).drop 0).take (wire.length-0) = wire
  rw [← Option.some.inj startAt, List.drop_zero, Nat.sub_zero, ← raw,
    valid.routine_length (List.mem_of_getElem? inside)]

theorem mainReader.afterArgs (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (suffix : rest <:+ dir.main) :
    ((mainReader dir).afterArgs rest).rest program = rest := by
  rw [← ReleaseLocations.parse_eq] at parsed
  obtain ⟨⟨plan, fee⟩, ok, eq⟩ := Option.map_eq_some_iff.mp parsed
  cases eq
  have valid := ReleaseLocations.parse_valid ok
  let main := (ReleaseLocations.directory program plan).main
  change ((program.drop plan.main.start).drop (0+(main.length-rest.length))).take
    (main.length-(main.length-rest.length)) = rest
  rw [Nat.zero_add, ← valid.main_eq.1]
  obtain ⟨pre, eq⟩ := suffix
  unfold main
  rw [← eq, List.length_append, Nat.add_sub_cancel, List.drop_left,
    Nat.add_sub_cancel_left, List.take_length]

def recordTail (b : UInt8) (rest : List UInt8) :=
  if b = 0x5d then 255::rest else rest

theorem drive.single (tail : cur.rest program = recordTail b rest)
    (count first len : Nat) :
    ∃ f, drive program count [{cur with batch := decide (b = 0x5d)}]
        {calleeReader cur first len with pos := len} = ⟨.walk, f, []⟩ ∧
      f.rest program = rest ∧ f.depth = cur.depth := by
  by_cases batch : b = 0x5d
  · rw [recordTail, if_pos batch] at tail
    let saved := {cur with batch := true}
    have wire : saved.rest program = 255::rest := tail
    refine ⟨saved.afterId program, ?_, Suspended.rest_after wire, rfl⟩
    rw [show decide (b = 0x5d) = true by simp [batch]]
    rw [drive, if_pos ⟨rfl, rfl⟩, if_pos rfl]
    change (match Batch.onWire true count (saved.rest program) with
      | .complete => drive program count [] (saved.afterId program)
      | .routine id => ⟨.routine id, saved.afterId program, []⟩
      | .invalid => ⟨.invalid, saved.afterId program, []⟩) = _
    rw [wire]
    rfl
  rw [recordTail, if_neg batch] at tail
  refine ⟨{cur with batch := false}, ?_, tail, rfl⟩
  rw [show decide (b = 0x5d) = false by simp [batch], drive,
    if_pos ⟨rfl, rfl⟩, if_neg (by change ¬ false = true; decide)]
  rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
