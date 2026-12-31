import VerifierFetch
import Zstd.Sequence.StartThreshold
import Zstd.Sequence.StartVerifier

/-! From a successful last sequence-table installation to look() or
    the shared rejection epilogue, with exact memory on both paths. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 80000

variable {domain : Nat → Prop} {s : Cpu} {u t v : Registers} {m : RAM} {fuel : Nat}

private theorem startBits_eq (input : ByteArray) (len : startSize u m = input.size)
    (data : ∀ i, i < input.size → (m (startBase u m + i)).toNat = Zstd.byteAt input i) :
    Zstd.startBits input = if startSize u m = 0 ∨ startByte u m = 0 then none
      else some (startLeft u m) := by
  by_cases empty : input.size = 0
  · have out := getElem?_neg input (input.size-1) (by omega)
    rw [Zstd.startBits, out, if_pos (Or.inl (len.trans empty))]
    rfl
  have live : input.size-1 < input.size := by omega
  have present := getElem?_pos input (input.size-1) live
  have byte : startByte u m = input[input.size-1].toNat := by
    simp only [startByte, len, readLE, Nat.mul_zero, Nat.add_zero, data _ live,
      Zstd.byteAt, present, Option.getD_some]
  by_cases zero : input[input.size-1] = 0
  · have nz : startByte u m = 0 := by rw [byte, zero]; rfl
    rw [Zstd.startBits, present, if_pos (Or.inr nz)]
    simp [guard, zero]
  have nz : input[input.size-1].toNat ≠ 0 := fun eq => zero (UInt8.toNat_inj.mp eq)
  have ok : ¬ (startSize u m = 0 ∨ startByte u m = 0) := by rw [len,byte]; exact not_or.mpr ⟨empty,nz⟩
  rw [Zstd.startBits, present, if_neg ok, startLeft, len, byte, Nat.mul_comm _ 8]
  simp [guard, zero]

theorem startLeft.wire (input : ByteArray) (len : startSize u m = input.size)
    (data : ∀ i, i < input.size → (m (startBase u m + i)).toNat = Zstd.byteAt input i)
    {left : Nat} (ok : Zstd.startBits input = some left) : startLeft u m = left := by
  rw [startBits_eq input len data] at ok
  split at ok
  · cases ok
  exact Option.some.inj ok

/-- The exit decision is the wire start marker test followed by comparison
    with the exact number of bits needed for all three initial states. -/
theorem startExit.wire (input : ByteArray) (len : startSize u m = input.size)
    (data : ∀ i, i < input.size → (m (startBase u m + i)).toNat = Zstd.byteAt input i) :
    startExit u m = 825 ↔
      Zstd.startBits input = some (startLeft u m) ∧ startWidth u m ≤ startLeft u m := by
  rw [startBits_eq input len data, startExit]
  split <;> split <;> simp <;> omega

theorem startBits (h : StartInput domain u t m)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+189) t m) :
    ∃ k v, Fixed u v ∧ Link.AtPC text domain s (fuel+k) (ZstdPC.block+startExit u m) v (startRAM u t m) ∧
      (startExit u m = 825 → StartReady u t m v) := by
  have mark := zstd_sequence_start.mark verifier_image h hit
  have fixed : Fixed u (sizeRegs u t m) :=
    (h.toFixed.put (i := 15) (by decide) (by decide) (startSize u m)).put
      (i := 11) (by decide) (by decide) 1
  by_cases live : startSize u m = 0
  · have fail : startExit u m = 502 := if_pos (Or.inl live)
    rw [if_pos live] at mark
    rw [fail, startRAM, if_pos live]
    exact ⟨4, _, fixed, mark, fun bad => False.elim ((by decide : 502 ≠ 825) bad)⟩
  rw [if_neg live] at mark
  have marker := zstd_sequence_start.marker verifier_image h live mark
  by_cases nz : startByte u m = 0
  · have fail : startExit u m = 502 := if_pos (Or.inr (Or.inl nz))
    have kept : Fixed u (markerRegs u t m) := by
      apply fixed.keep
      intro i quiet
      simp [volatile] at quiet
      have other : i ≠ 11 ∧ i ≠ 14 ∧ i ≠ 15 := by omega
      simp only [markerRegs, lastRegs, put, other, ↓reduceIte]
    rw [if_pos nz] at marker
    rw [fail]
    exact ⟨12, _, kept, marker, fun bad => False.elim ((by decide : 502 ≠ 825) bad)⟩
  rw [if_neg nz] at marker
  obtain ⟨k,v,ready,path⟩ := zstd_sequence_start.threshold verifier_image h live nz marker
  have same : Preserved t v := by
    intro i quiet
    apply ready.same
    simp [volatile] at quiet
    omega
  rw [Nat.add_assoc (fuel+4) 8 k, Nat.add_assoc fuel 4 (8+k), ← Nat.add_assoc 4 8 k] at path
  exact ⟨12+k, _, h.toFixed.keep same, path, fun _ => ready⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
