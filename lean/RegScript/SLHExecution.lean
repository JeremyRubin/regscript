import RegScript.SLHWire

namespace RegScript.SLH
open VM

private theorem chainRounds_congr (ctx : Context) (check) (pre : Bytes) (width n first rounds : Nat)
    (state : Bytes) :
    chainRounds {ctx with schnorr := check} pre width n first rounds state =
      chainRounds ctx pre width n first rounds state := by
  induction rounds generalizing first state with
  | zero => rfl
  | succ r ih => simp only [chainRounds, ih, hashN]

private theorem pathLevels_congr (ctx : Context) (check) (pre : Bytes)
    (width n level index depth : Nat) (node : Bytes) (st : Machine) :
    pathLevels {ctx with schnorr := check} pre width n level index depth node st =
      pathLevels ctx pre width n level index depth node st := by
  induction depth generalizing level index node st with
  | zero => rfl
  | succ d ih => simp only [pathLevels, ih, hashN]

private theorem base_congr (ctx : Context) (check) (it : Option Nat) (header : UInt8)
    (args : Bytes) (s : Machine) :
    base {ctx with schnorr := check} it header args s = base ctx it header args s := by
  unfold base
  split <;> first | rfl | simp only [path, chain, hashN, chainRounds_congr, pathLevels_congr]

set_option maxRecDepth 4000 in
/-- Changing the native Schnorr callback preserves the complete result for
every stream, including malformed signatures and insufficient budgets. -/
theorem schnorr_independent (ctx : Context) (check) (k w : Bytes) (hk : k.length = 32) (funds : Nat) :
    evalLeaf {ctx with schnorr := check} (program k) w funds = evalLeaf ctx (program k) w funds := by
  simp only [evalLeaf, scan_program k hk]
  simp only [code, prelude, forsCompress, forsBody, layerBody, wotsBody, compareRoot,
    List.cons_append, List.nil_append, execCode, execInstr]
  simp (config := { decide := true }) only [base_congr, if_false]

end RegScript.SLH
