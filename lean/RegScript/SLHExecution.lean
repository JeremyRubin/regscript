import RegScript.SLHSighashOnly

namespace RegScript.SLH
open VM

/-- Changing the native Schnorr callback preserves the complete result for
every stream, including malformed signatures and insufficient budgets. -/
theorem schnorr_independent (ctx : Context) (check) (k w : Bytes) (hk : k.length = 32) (funds : Nat) :
    evalLeaf {ctx with schnorr := check} (program k) w funds = evalLeaf ctx (program k) w funds :=
  sighash_only _ _ k w hk funds rfl rfl

end RegScript.SLH
