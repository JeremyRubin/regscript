import RegScript.Base

/-! Private bounded iteration for executable RegScript Base contexts.
The outer instruction owns the tariff and public dispatch count. -/
namespace RegScript.BaseMode
open VM

def repeatFrom (step : Nat → α → Option α) (first : Nat) : Nat → α → Option α
  | 0, value => some value
  | count + 1, value => do
    repeatFrom step (first + 1) count (← step first value)

def chain (ctx : Context) (pre : Bytes) (width size : Nat) :=
  repeatFrom fun j value => hashN ctx size (pre ++ bigEndian j width ++ value)

theorem chain_eq (ctx : Context) (pre : Bytes) (w n first rounds : Nat) (value : Bytes) :
    chain ctx pre w n first rounds value = chainRounds ctx pre w n first rounds value := by
  induction rounds generalizing first value with
  | zero => rfl
  | succ rounds ih =>
    simp only [chain, repeatFrom, chainRounds]
    cases hashN ctx n (pre ++ bigEndian first w ++ value) with
    | none => rfl
    | some v => exact ih _ _

structure PathState where
  node : Bytes
  index : Nat
  input : Machine

def pathStep (ctx : Context) (pre : Bytes) (w n height : Nat) (s : PathState) :
    Option PathState := do
  let (other, input) ← s.input.read n
  let pair := if s.index % 2 == 0 then s.node ++ other else other ++ s.node
  let parent := s.index / 2
  let node ← hashN ctx n (pre ++ bigEndian height w ++ bigEndian parent w ++ pair)
  return ⟨node, parent, input⟩

def path (ctx : Context) (pre : Bytes) (w n level index depth : Nat) (node : Bytes)
    (input : Machine) : Option (Bytes × Machine) :=
  (repeatFrom (pathStep ctx pre w n) (level + 1) depth ⟨node,index,input⟩).map
    fun s => (s.node, s.input)

theorem path_eq (ctx : Context) (pre : Bytes) (w n level index depth : Nat) (node : Bytes)
    (input : Machine) :
    path ctx pre w n level index depth node input =
      pathLevels ctx pre w n level index depth node input := by
  induction depth generalizing level index node input with
  | zero => rfl
  | succ depth ih =>
    unfold path
    simp only [repeatFrom, pathLevels, pathStep]
    cases input.read n with
    | none => simp
    | some pair =>
      obtain ⟨sibling, next⟩ := pair
      simp only [Option.bind_some, pure, bind]
      split <;> rename_i side <;>
        generalize hashN ctx n _ = digest <;> cases digest with
        | none => rfl
        | some v => exact ih _ _ _ _

end RegScript.BaseMode
