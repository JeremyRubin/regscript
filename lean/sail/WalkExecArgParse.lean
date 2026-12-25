import WalkExecArgMemory

/-! Invert the actual release parser on literal operands. In particular,
  a literal cannot have come from either bank selector and its length
  word matches the number of borrowed bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch

theorem readLiteral (read : readArg cursors bs = some (.literal value, rest)) :
    ∃ tail wire, u32 bs = some (0,tail) ∧ u32 tail = some (value.length,wire) ∧
      value.length ≤ 520 ∧ value.length ≤ wire.length ∧ value = wire.take value.length ∧
      rest = wire.drop value.length := by
  cases first : u32 bs with
  | none => simp [readArg, first] at read
  | some pair =>
    obtain ⟨source, tail⟩ := pair
    cases second : u32 tail with
    | none => simp [readArg, first, second] at read
    | some pair =>
      obtain ⟨n, wire⟩ := pair
      by_cases zero : source = 0
      · subst source
        by_cases small : n ≤ 520
        · simp [readArg, first, second, guard, small] at read
          change ((if n ≤ wire.length then some (wire.take n, wire.drop n) else none).bind
            fun t => some (Arg.literal t.1, t.2)) = _ at read
          split at read
          · rename_i inside
            simp at read
            obtain ⟨rfl,rfl⟩ := read
            exact ⟨tail, wire, rfl, by simp [second, List.length_take, inside],
              by simp [List.length_take, inside, small], by simp [List.length_take, inside],
              by simp [List.length_take, inside], by simp [List.length_take, inside]⟩
          contradiction
        simp [readArg, first, second, guard, small, failure] at read
      by_cases valid : source ≤ 2*cursors <;>
        simp [readArg, first, second, zero, guard, valid, failure] at read

theorem readLiterals (read : readArgs cursors (remaining+1) bs =
    some ((value::values).map Arg.literal, rest)) :
    ∃ after, readArg cursors bs = some (.literal value, after) ∧
      readArgs cursors remaining after = some (values.map Arg.literal, rest) := by
  cases first : readArg cursors bs with
  | none => simp [readArgs, first] at read
  | some pair =>
    obtain ⟨arg, after⟩ := pair
    cases second : readArgs cursors remaining after with
    | none => simp [readArgs, first, second] at read
    | some pair =>
      obtain ⟨args, last⟩ := pair
      simp [readArgs, first, second] at read
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := read
      exact ⟨after, rfl, second⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
