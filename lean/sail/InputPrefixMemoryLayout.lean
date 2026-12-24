import InputPrefixMemory
import InputDebitLayout

/-! Carry the input layout through pooled initialization. The status word
  ends exactly where the arena header begins. Keeping the optional output
  away from the first 4080 workspace bytes suffices for the live fields. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {m : RAM} {r : Registers}
  {base wire slots width addr : Nat} {program : List UInt8} {bytes : List Nat}

theorem Layout.initialize (h : Layout domain base (r 10) wire slots width program addr bytes m)
    (top : base+496 = frame r)
    (prog : OutsideOutput r wire program.length)
    (rom : OutsideOutput r addr bytes.length)
    (work : OutsideOutput r (r 10) 4080) :
    Layout domain base (r 10) wire slots width program addr bytes (initialized m r) := by
  have gap := h.gap
  have safe := h.wireSafe
  have const := h.constants
  have programGap := h.apart.wire
  have constGap := h.apart.rom
  have := h.headerSize
  unfold OutsideInput at gap safe const
  unfold AwayFromWorkspace at programGap constGap
  unfold OutsideOutput at prog rom work
  have kept (k : Nat) (lo : r 10 ≤ k) (hi : k < r 10+4080)
      (live : k < r 10+4048 ∨ r 10+4052 ≤ k) : initialized m r k = m k :=
    initialized_keep r m k (by omega) (by omega) live
  refine { h with
    byte := ?_, rom := ⟨h.rom.mapped, ?_⟩,
    header := h.header.keep (fun k lo hi => kept k (by omega) (by omega) (by omega)),
    overflow := (read_same _ _ (fun k lo hi => kept k (by omega) (by omega) (by omega))).trans h.overflow,
    external := (read_same _ _ (fun k lo hi => kept k lo (by omega) (by omega))).trans h.external }
  · intro i b atByte
    have : i < program.length := (List.getElem?_eq_some_iff.mp atByte).choose
    exact (read_same _ _ fun k lo hi =>
      initialized_keep r m k (by omega) (by omega) (by omega)).trans (h.byte i b atByte)
  intro i hi
  exact (initialized_keep r m _ (by omega) (by omega) (by omega)).trans (h.rom.bytes i hi)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
