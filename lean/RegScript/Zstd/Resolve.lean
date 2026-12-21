import RegScript.Zstd.Recovery

namespace RegScript.Zstd.Resolve
open RestrictedC.Verifier (Expr Stmt Program)

private structure State where
  recent : List UInt32
  index : Option UInt32 := none
  offset : Option UInt32 := none

section
variable (value : UInt32) (noLit : Bool)

/- The conditional must evaluate only one arm. Index three selects
the decrement and would be outside the caller's three-word array. -/
mutual
  private def word (s : State) : Expr → Option UInt32
    | .num n "int" | .convert .integral "unsigned int" (.num n "int") => some n.toUInt32
    | .convert .integral "unsigned int" (.load (.param "no_literals" "_Bool")) =>
      some noLit.toNat.toUInt32
    | .load (.param "value" "unsigned int") => some value
    | .load (.var "index" "unsigned int") => s.index
    | .load (.var "offset" "unsigned int") => s.offset
    | .load (.index "unsigned int" (.load (.param "recent" "unsigned int *")) i) => do
      s.recent[(← word s i).toNat]?
    | .op "+" "unsigned int" x y => return (← word s x) + (← word s y)
    | .op "-" "unsigned int" x y => return (← word s x) - (← word s y)
    | .cond "unsigned int" c x y => do
      if ← test s c then word s x else word s y
    | _ => none

  private def test (s : State) : Expr → Option Bool
    | .op "<=" "int" x y => return (← word s x) ≤ (← word s y)
    | .op ">" "int" x y => return (← word s x) > (← word s y)
    | .op "==" "int" x y => return (← word s x) = (← word s y)
    | .unary "!" "int" x => return (← word s x) = 0
    | _ => none
end

private def store (s : State) (x : UInt32) : Expr → Option State
  | .var "index" "unsigned int" => some {s with index := some x}
  | .var "offset" "unsigned int" => some {s with offset := some x}
  | .index "unsigned int" (.load (.param "recent" "unsigned int *")) i => do
    let j := (← word value noLit s i).toNat
    guard (j < s.recent.length)
    return {s with recent := s.recent.set j x}
  | _ => none

private abbrev Reply := Option (Nat × Recent)
private abbrev Continue := State → Reply

-- Returning from either branch skips all remaining statements.
mutual
  private def execute (s : State) (next : Continue) : Stmt → Reply
    | .absent => next s
    | .block xs => sequence s next xs
    | .declare [⟨"index","unsigned int",some x,none,false⟩,
        ⟨"offset","unsigned int",none,none,false⟩] => do
      next {s with index := some (← word value noLit s x), offset := none}
    | .branch c yes no => do
      if ← test value noLit s c then execute s next yes else execute s next no
    | .eval (.op "=" "unsigned int" lhs rhs) => do
      next (← store value noLit s (← word value noLit s rhs) lhs)
    | .ret x => do
      let [a,b,c] := s.recent | none
      return ((← word value noLit s x).toNat, ⟨a.toNat,b.toNat,c.toNat⟩)
    | _ => none

  private def sequence (s : State) (next : Continue) : List Stmt → Reply
    | [] => next s
    | x :: xs => execute s (fun t => sequence t next xs) x
end
end

def run (v : Nat) (noLit : Bool) (r : Recent) : Program → Option (Nat × Recent)
  | ⟨"resolve_offset","unsigned int","static inline ",
      [⟨"value","unsigned int",none,none,false⟩,⟨"no_literals","_Bool",none,none,false⟩,
       ⟨"recent","unsigned int *",none,none,false⟩],body⟩ =>
    execute v.toUInt32 noLit {recent := [r.first.toUInt32,r.second.toUInt32,r.third.toUInt32]}
      (fun _ => none) body
  | _ => none

def imported :=
  (Recovery.imports.find? (fun x => x.program.name == "resolve_offset")).get (by rfl)

def Valid (r : Recent) : Prop :=
  0 < r.first ∧ r.first < 2^32 ∧ r.second < 2^32 ∧ r.third < 2^32

private theorem skip {b : Bool} {yes no result : Reply} (off : b = false)
    (done : no = result) : (if b then yes else no) = result := by simp [off, done]

set_option maxRecDepth 8192

/-- Check the returned distance and all three words, even on a zero
decrement result. Rejecting zero is the caller's responsibility. -/
theorem run_eq (v : Offset) (noLit : Bool) (r : Recent)
    (fits : v.val < 2^32) (valid : Valid r) :
    run v.val noLit r imported.program =
      some ((resolve v noLit r).first, resolve v noLit r) := by
  obtain ⟨positive,ha,hb,hc⟩ := valid
  have a := UInt32.toNat_ofNat_of_lt' ha
  have b := UInt32.toNat_ofNat_of_lt' hb
  have c := UInt32.toNat_ofNat_of_lt' hc
  have same : Recent.mk r.first.toUInt32.toNat r.second.toUInt32.toNat
      r.third.toUInt32.toNat = r := by rw [a,b,c]
  conv => rhs; rw [← same]
  obtain ⟨v,hv⟩ := v
  dsimp only at fits ⊢
  have codes : v = 1 ∨ v = 2 ∨ v = 3 ∨ 3 < v := by omega
  rcases codes with rfl | rfl | rfl | large
  · cases noLit <;> rfl
  · cases noLit <;> rfl
  · cases noLit
    · rfl
    · have one : 1 ≤ r.first.toUInt32 := UInt32.le_iff_toNat_le.mpr (by simpa [a])
      change some ((r.first.toUInt32 - 1).toNat,
        Recent.mk (r.first.toUInt32 - 1).toNat r.first.toUInt32.toNat r.second.toUInt32.toNat) = _
      rw [UInt32.toNat_sub_of_le _ _ one]
      rfl
  · have code : v.toUInt32.toNat = v := UInt32.toNat_ofNat_of_lt' fits
    have gt : 3 < v.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by simpa [code])
    refine skip (decide_eq_false (show ¬v.toUInt32 ≤ 3 from UInt32.not_le.mpr gt)) ?_
    change some ((v.toUInt32 - 3).toNat,
      Recent.mk (v.toUInt32 - 3).toNat r.first.toUInt32.toNat r.second.toUInt32.toNat) = _
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_of_lt gt),code]
    simp [resolve, RestrictedC.resolveProgram, RestrictedC.OffsetProgram.eval,
      RestrictedC.OffsetProgram.index, Nat.not_le.mpr large]

theorem initial : Valid initialSeq.recent := by
  simp [Valid, initialSeq]

private theorem preserved {v : Offset} {noLit : Bool} {r : Recent}
    (fits : v.val < 2^32) (valid : Valid r) (accepted : (resolve v noLit r).first ≠ 0) :
    Valid (resolve v noLit r) := by
  refine ⟨Nat.pos_of_ne_zero accepted,?_⟩
  obtain ⟨_,a,b,c⟩ := valid
  by_cases zero : RestrictedC.resolveProgram.index v.val noLit = 0
  · simp only [resolve, RestrictedC.OffsetProgram.eval, if_pos zero]
    exact ⟨a,b,c⟩
  · simp only [resolve, RestrictedC.OffsetProgram.eval, if_neg zero]
    refine ⟨?_,a,?_⟩
    · split
      · split
        · omega
        · split <;> assumption
      · omega
    · split <;> assumption

/-- Each successful native command uses the offset symbol and the first
extra bits to obtain this distance and the next valid history. -/
theorem step {input tables st left lit room r n cmd}
    (valid : Valid r) (ok : nativeStep input tables st left lit room r n = some cmd) :
    Valid cmd.recent ∧
    ∃ o, tables.of.entries[st.of]? = some o ∧
      run (2^o.symbol + bitRead input (left - o.symbol) o.symbol)
        (cmd.step.literals == 0) r imported.program = some (cmd.step.distance,cmd.recent) := by
  rw [nativeStep_eq, wordRead_eq] at ok
  simp only [seqStep, bind, pure, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,o,ho,_,_,_,small,_,_,_,_,⟨_,_,_,_⟩,bits,_,_,_,_,_,_,rest⟩ := ok
  simp [guard] at small
  simp [seqOps, three, guard, Option.bind_eq_some_iff] at bits
  obtain ⟨_,rfl,_,_,_⟩ := bits
  have hi : 2^o.symbol ≤ 131072 := Nat.pow_le_pow_right (by decide) small
  have low := bitRead_bound input (left - o.symbol) o.symbol
  let v : Offset := ⟨2^o.symbol + bitRead input (left - o.symbol) o.symbol,
    Nat.add_pos_left (Nat.two_pow_pos _) _⟩
  have fits : v.val < 2^32 := by dsimp [v]; omega
  split at rest <;> simp only [Option.bind_some, Option.bind_eq_some_iff] at rest
  · obtain ⟨_,accepted,last⟩ := rest
    cases last
    simp [guard] at accepted
    exact ⟨preserved fits valid accepted,o,ho,run_eq v _ r fits valid⟩
  · obtain ⟨⟨_,_,_,_⟩,_,_,accepted,last⟩ := rest
    cases last
    simp [guard] at accepted
    exact ⟨preserved fits valid accepted,o,ho,run_eq v _ r fits valid⟩

end RegScript.Zstd.Resolve
