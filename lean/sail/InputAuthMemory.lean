import InputAuth
import RegScript.RV.Verifier.OperandReader

/-! The four stores are confined to a 32-byte part of the input frame.
  The verifier context, spilled program and pool balance remain readable. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel callback user wire bytes : Nat} {ticks : UInt32}

theorem authWord (hit : Link.AtPC text domain s fuel pc w m)
    (i : Nat) (physical : 0 < i ∧ i < 32) : w i < 2^64 := by
  obtain ⟨_, _, ready, _⟩ := hit
  obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
  change word.toNat = w (i-1+1) at eq
  rw [Nat.sub_add_cancel physical.1] at eq
  rw [← eq]
  exact word.isLt

theorem authSpills.keep : AuthWrites base (authSpills m base w) m := by
  intro k away
  unfold authSpills
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]

theorem authRAM.keep : AuthWrites base (authRAM m base w) m := by
  intro k away
  rw [authRAM, store_outside _ _ _ _ _ (by omega)]
  exact authSpills.keep k away

theorem AuthWrites.read (same : AuthWrites base a m) (n p : Nat)
    (away : p+n ≤ base+8 ∨ base+40 ≤ p) : readLE a n p = readLE m n p :=
  read_same _ _ fun k lo hi => same k (by omega)

theorem authRAM.fields (args : AuthInput domain base w m callback user wire bytes ticks)
    (hit : Link.AtPC text domain s fuel pc w m) :
    AuthFields (authRAM m base w) base w wire bytes ticks := by
  have out := authWord hit 16 (by decide)
  have work := authWord hit 10 (by decide)
  have pool := authWord hit 15 (by decide)
  refine ⟨?_, ?_, ?_,
    (authRAM.keep.read 8 (base+424) (by omega)).trans args.program,
    (authRAM.keep.read 8 (base+432) (by omega)).trans args.length,
    (authRAM.keep.read 4 (w 15) args.safe).trans args.balance⟩
  all_goals simp (disch := omega) only [authRAM, authSpills, Verifier.read_disjoint, read_store]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
