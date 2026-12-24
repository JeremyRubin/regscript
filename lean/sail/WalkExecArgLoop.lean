import WalkExecArgStep

/-! Iterate the linked reader, debit and register write for an entire
  list of literal arguments. A failed debit stops immediately even
  after earlier writes and imported memmoves. -/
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
variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st final : ReleaseMachine.State}

theorem ArgPost.prefix {answer : Option ReleaseMachine.State}
    (post : ArgPost text domain l v w backPC a workspace width p len id arity next calls
      remaining rest answer s)
    (writes : ArgWrites v w workspace width a m)
    (total : next.spent + next.remaining = work.spent + work.remaining) :
    ArgPost text domain l v w backPC m workspace width p len id arity work calls
      remaining rest answer s := by
  obtain ⟨z, later, result⟩ := post
  refine ⟨z, later.trans writes, ?_⟩
  cases answer with
  | none => exact result
  | some st =>
    obtain ⟨fee, fuel, t, sum, mem, iter⟩ := result
    exact ⟨fee, fuel, t, sum.trans total, mem, iter⟩

theorem Writer.literals (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (state : ArgState domain v w m workspace width p len id arity work calls bs st)
    (code : WriteCode text l writePC cell) (ops : Batch.ArgumentCode text l reader take)
    (iter : Batch.Iteration text domain s l w backPC (poolBase v) (row v id.toNat)
      fuel remaining arity t m)
    (read : readArgs banks.length remaining bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    Link.ThroughMoves text domain
      (ArgPost text domain l v w backPC m workspace width p len id arity work calls 0 rest
        (loadArgs effects banks (values.map Arg.literal) (t 22) st)) s := by
  induction remaining generalizing s m bs values st work fuel t with
  | zero =>
    simp [readArgs] at read
    obtain ⟨rfl, rfl⟩ := read
    exact .done ⟨m, .refl, work, fuel, t, rfl, state, iter⟩
  | succ remaining ih =>
    cases values with
    | nil =>
      simp [readArgs, Option.bind_eq_some_iff] at read
    | cons value values =>
      obtain ⟨after, one, more⟩ := readLiterals read
      have fits : width = 520 ∨ value.length ≤ width :=
        capacity.imp_right fun all => all value (by simp)
      have others : width = 520 ∨ ∀ val ∈ values, val.length ≤ width :=
        capacity.imp_right fun all val h => all val (List.mem_cons_of_mem _ h)
      have single := visit.stepLiteral entry space state code ops iter one model limit fits
      simp only [List.map_cons, loadArgs, bind]
      apply single.bind
      rintro back ⟨a, writes, out⟩
      cases result : ReleaseBatch.load effects banks (t 22) st (.literal value) with
      | none =>
        rw [result] at out
        exact .done ⟨a, writes, out⟩
      | some loaded =>
        rw [result] at out
        obtain ⟨next, k, u, total, mem, step⟩ := out
        have idx := iter.index
        have nxt := step.index
        have eq : u 22 = t 22+1 := by omega
        have run := ih mem step more others
        rw [eq] at run
        exact run.map fun _ post => post.prefix writes total

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
