import RegScript.Nano.Curve.Point

namespace RegScript.NanoBase.Ladder
open Std.Tactic.BVDecide VM.Schnorr PointCircuit Field

private def round (p c : BVExpr w) (g key both : Wires w) (s e : BVExpr w)
    (acc : Wires w) (i : Nat) :=
  let challenge := BVExpr.extract i 1 e
  let term := pick (.extract i 1 s) (pick challenge both g) (pick challenge key infinity)
  PointCircuit.add p c (PointCircuit.double p c acc) term

private def step (p c : Int) (g key both : Point) (s e : Nat) (acc : Point) (i : Nat) :=
  let term := if s.testBit i then (if e.testBit i then both else g)
    else if e.testBit i then key else inf
  VM.Schnorr.add nativeArithmetic p c (VM.Schnorr.double nativeArithmetic p c acc) term

def ladder (p c : BVExpr w) (g key : Wires w) (s e : BVExpr w) :=
  (List.range w).reverse.foldl (round p c g key (PointCircuit.add p c g key) s e) infinity

private theorem round_eq (p c : BVExpr w) (g key both acc : Wires w) (s e : BVExpr w) (a) (i : Nat)
    (width : 8 < 2^w) (hw : 0 < w) (hp : 0 < nat a p) :
    pointValue a (round p c g key both s e acc i) =
      step (val a p) (val a c) (pointValue a g) (pointValue a key) (pointValue a both)
        (nat a s) (nat a e) (pointValue a acc) i := by
  rw [round, PointCircuit.add_eq _ _ _ _ _ width hw hp, double_eq _ _ _ _ width hw hp]
  simp only [step,pick_eq,infinity_eq a hw,BVExpr.eval_extract,BitVec.getLsbD_extractLsb']
  simp [nat,BitVec.getLsbD]
  rfl

private theorem leading (p c : Int) (g key both : Point) (s e : Nat) (m t : Nat)
    (hs : s < 2^m) (he : e < 2^m) :
    (List.range' m t).reverse.foldl (step p c g key both s e) inf = inf := by
  have loop (xs : List Nat) (ok : ∀ i ∈ xs, m ≤ i) :
      xs.foldl (step p c g key both s e) inf = inf := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      have exp := Nat.pow_le_pow_right (by decide : 0 < 2) (ok i (by simp))
      have sb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs exp)
      have eb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le he exp)
      have advance : step p c g key both s e inf i = inf := by
        simp [step,sb,eb,VM.Schnorr.double,VM.Schnorr.add,inf]
      rw [List.foldl_cons,advance]
      exact ih (fun j hj => ok j (by simp [hj]))
  exact loop _ (fun i hi => by simpa using (List.mem_range'_1.mp (List.mem_reverse.mp hi)).1)

theorem ladder_eq (p c : BVExpr w) (g key : Wires w) (s e : BVExpr w) (a)
    (width : 8 < 2^w) (hw : 0 < w) (hp : 0 < nat a p) :
    pointValue a (ladder p c g key s e) = multiplyAddWith nativeArithmetic
      (val a p) (val a c) (pointValue a g) (pointValue a key) (nat a s) (nat a e) := by
  let both := PointCircuit.add p c g key
  let f := step (val a p) (val a c) (pointValue a g) (pointValue a key) (pointValue a both) (nat a s) (nat a e)
  have loop (xs : List Nat) (acc : Wires w) :
      pointValue a (xs.foldl (round p c g key both s e) acc) = xs.foldl f (pointValue a acc) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons i rest ih => rw [List.foldl_cons,List.foldl_cons,ih,round_eq _ _ _ _ _ _ _ _ _ _ width hw hp]
  let m := (max (nat a s) (nat a e)).log2 + 1
  have size : m ≤ w := by
    have ub : max (nat a s) (nat a e) < 2^w := Nat.max_lt.mpr ⟨(s.eval a).isLt,(e.eval a).isLt⟩
    by_cases h : max (nat a s) (nat a e) = 0
    · simp [m,h]; omega
    · exact Nat.succ_le_of_lt ((Nat.log2_lt h).mpr ub)
  have split : List.range w = List.range m ++ List.range' m (w-m) := by
    have h := @List.range'_append_1 0 m (w-m)
    simpa [List.range_eq_range', Nat.add_sub_of_le size] using h.symm
  have bound := @Nat.lt_log2_self (max (nat a s) (nat a e))
  rw [ladder,loop _ infinity, infinity_eq _ hw, split,List.reverse_append,List.foldl_append,
    show (List.range' m (w-m)).reverse.foldl f inf = inf from leading _ _ _ _ _ _ _ _ _
      (Nat.lt_of_le_of_lt (Nat.le_max_left ..) bound) (Nat.lt_of_le_of_lt (Nat.le_max_right ..) bound)]
  unfold multiplyAddWith
  simp only [List.forIn_pure_yield_eq_foldl, f, both, PointCircuit.add_eq _ _ _ _ _ width hw hp]
  rfl

end RegScript.NanoBase.Ladder
