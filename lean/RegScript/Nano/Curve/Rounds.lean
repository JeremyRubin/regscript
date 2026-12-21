import RegScript.Nano.Values.Fields
import RegScript.Nano.Encoding.Bytes
import RegScript.ReleaseHashRounds

namespace RegScript.NanoBase.Rounds
open VM Arithmetic

private def digest (ctx : Context) (n : Nat) (data : Bytes) : Option Bytes := do
  let value := ctx.sha256 data
  guard (value.length = 32)
  return value.take n

private theorem digest_eq : digest = VM.hashN := by funext ctx n data; simp [digest, VM.hashN]

private def iterate (step : Nat → α → Option α) (first : Nat) : Nat → α → Option α
  | 0, v => some v
  | rounds+1, v => do iterate step (add first 1) rounds (← step first v)

private theorem iterate_eq (step : Nat → α → Option α) (first rounds : Nat) (v : α) :
    iterate step first rounds v = BaseMode.repeatFrom step first rounds v := by
  induction rounds generalizing first v with
  | zero => rfl
  | succ k ih => simp only [iterate, BaseMode.repeatFrom, add_eq, ih]

def chain (_ : Bool) (ctx : Context) (parts : List Bytes) (w n first stop : Nat) (state : Bytes) := do
  guard (1 ≤ w ∧ w ≤ 8 ∧ first ≤ stop ∧ stop ≤ 255)
  iterate (fun j v => digest ctx n (parts.flatten ++ Fields.bigEndian j w ++ v))
    first (sub stop first) state

theorem chain_eq : chain = CSource.ReleaseHashRounds.chain := by
  funext c ctx parts w n first stop state
  cases c <;> try rw [CSource.ReleaseHashRounds.chain_eq]
  all_goals simp only [chain, CSource.ReleaseHashRounds.chain, Bool.false_eq_true,
    ↓reduceIte, BaseMode.chain, iterate_eq, Fields.bigEndian_eq, sub_eq, digest_eq]

private def pathStep (ctx : Context) (pre : Bytes) (w n level : Nat) (s : BaseMode.PathState) :
    Option BaseMode.PathState := do
  guard (n ≤ 520 ∧ n ≤ s.input.stream.length)
  let other := s.input.stream.take n
  let pair := if s.index.testBit 0 then other ++ s.node else s.node ++ other
  let parent := s.index >>> 1
  let node ← digest ctx n (pre ++ Fields.bigEndian level w ++ Fields.bigEndian parent w ++ pair)
  return ⟨node, parent, {s.input with stream := s.input.stream.drop n}⟩

private theorem pathStep_eq : pathStep = BaseMode.pathStep := by
  funext ctx pre w n level s
  by_cases size : n ≤ 520 ∧ n ≤ s.input.stream.length <;>
    by_cases bit : s.index % 2 = 0 <;>
    simp [pathStep, BaseMode.pathStep, Machine.read, guard, size, bit, failure,
      Fields.bigEndian_eq, digest_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  all_goals have := Nat.mod_lt s.index (by decide : 0 < 2); simp [show s.index % 2 = 1 by omega]

def path (_ : Bool) (ctx : Context) (pre : Bytes) (w n index depth : Nat) (node siblings : Bytes) :=
  do
    guard (1 ≤ w ∧ w ≤ 8 ∧ n ≤ 520 ∧ index < 256^w ∧ depth ≤ 127 ∧ siblings.length = mul depth n)
    let state ← iterate (pathStep ctx pre w n) 1 depth ⟨node,index,{stream := siblings}⟩
    return state.node

theorem path_eq : path = CSource.ReleaseHashRounds.path := by
  funext c ctx pre w n index depth node siblings
  cases c <;> try rw [CSource.ReleaseHashRounds.path_eq]
  all_goals
    simp only [path, CSource.ReleaseHashRounds.path, Bool.false_eq_true, ↓reduceIte, BaseMode.path,
      iterate_eq, pathStep_eq, mul_eq, Nat.zero_add]
    congr 1
    funext witness
    cases BaseMode.repeatFrom (BaseMode.pathStep ctx pre w n) 1 depth
        ⟨node,index,{stream := siblings}⟩ <;> rfl

end RegScript.NanoBase.Rounds
