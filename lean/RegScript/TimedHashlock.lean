import RegScript.CSourceReleaseBody
import RegScript.Hash

/-! The six-block hashlock from "How Lean checks the RegScript binary". -/
namespace RegScript.TimedHashlock

open VM

/-- A plain 16-bit block count has both the disable and time flags clear.
    TIMELOCK checks the input field. The node checks the coin's age. -/
theorem six_blocks (ctx : Context) (s : UInt32) (blocks : s.toNat < 65536) :
    timelock {ctx with version := 2, sequence := s} CTimelock.Mode.blocks.op [6] =
      some () ↔ 6 ≤ s.toNat := by
  have decoded : PolicyNumber.timelockAmount [6] = some 6 := by decide +kernel
  have enabled : s.toNat < 2^31 := by omega
  have unit : s.toNat.testBit 22 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]
    rfl
  simp [timelock, CTimelock.Mode.op, decoded, enabled, unit, Nat.mod_eq_of_lt blocks, guard]

-- Keep the actual VERIFY_EQUAL literal independent of the supplied witness.
def program : Bytes :=
  [0x80,0x05, 0x22,0x01,0x06, 0x57,0x02, 0x00,0x07, 0x11,0x3f,0x00, 0xc1,0xa0,
   0x6b,0x88,0xc0,0x87,0x24,0x7a,0xa2,0xf0,0x7e,0xe1,0xc5,0x95,0x6b,0x8e,0x1a,0x9f,
   0x4c,0x7f,0x89,0x2a,0x70,0xe3,0x24,0xf1,0xbb,0x3d,0x16,0x1e,0x05,0xca,0x10,0x7b]

/-- The caller authenticates the raw leaf, supplies 20 ticks and completes
    cleanup successfully. The script uses only the SHA-256 digest service. -/
def spend (sequence : UInt32) (secret : String) : PooledEntry.Observation :=
  let input : PooledEntry.Input :=
    ⟨secret.toUTF8.data.toList, program, program.length, [0xdb], none⟩
  let host : ReleaseMachine.Host := {
    program
    context := ⟨Hash.sha256, id, id, fun _ _ _ _ => false, fun _ _ => none, 0, sequence, 2⟩
    schnorr := fun _ _ _ _ => none }
  PooledEntry.pooled input 20
    (ReleaseInterpreter.bodyServices ReleaseInterpreter.run host (fun _ _ _ => true) true)

theorem too_early : spend 5 "bitcoin" = ⟨false, 0, {}⟩ := by decide +kernel

theorem at_six : spend 6 "bitcoin" =
    ⟨true, 0, {spent := 20, dispatches := 5, hashCalls := 1, hashBlocks := 1}⟩ := by
  decide +kernel

theorem wrong_secret : spend 6 "citcoin" = ⟨false, 0, {}⟩ := by decide +kernel

end RegScript.TimedHashlock
