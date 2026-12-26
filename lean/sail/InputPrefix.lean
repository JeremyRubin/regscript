import InputItem

/-! Live operands before the physical size check in verify_input. The
  program length used for pricing has already been replaced by its wire
  size. The decoded length remains in the witness descriptor. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure PrefixRegs (r w : Registers) (len callback sent : Nat) : Prop where
  kept : Preserved r w
  workspace : w 10 = r 10
  verifier : w 11 = r 11
  items : w 12 = r 12
  count : w 13 = r 13
  pool : w 15 = r 15
  output : w 16 = r 16
  wireSize : w 5 = sent
  «partial» : w 17 = 1 + itemSize len
  auth : w 28 = callback

/-- The descriptor reads precede the size checks. -/
structure PrefixData (domain : Nat → Prop) (m : RAM) (r : Registers)
    (stream len wire bytes callback : Nat) : Prop where
  workspace : r 10 ≠ 0
  verifier : r 11 ≠ 0
  items : r 12 ≠ 0
  count : r 13 = 3 ∨ r 13 = 4
  slot : Mapped domain 8 (r 11+24)
  auth : readLE m 8 (r 11+24) = callback
  nonnull : callback ≠ 0
  first : WitnessItem domain m (r 12) stream len
  program : WitnessItem domain m (r 12+16) wire bytes

structure PrefixInput (domain : Nat → Prop) (m : RAM) (r : Registers)
    (stream len wire bytes callback : Nat) : Prop
    extends PrefixData domain m r stream len wire bytes callback where
  «partial» : 1 + itemSize len ≤ 4000000
  decoded : bytes ≤ 4000000
  transmitted : r 14 ≤ 4000000

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
