import Zstd.Sequence.LookShort
import Zstd.Sequence.LookVerifier
import Zstd.Sequence.Wide
import Zstd.Sequence.StartState

/-! The linked reverse reader selects the final eight bytes of the
    live prefix. It left-aligns shorter inputs without touching the
    bytes before the buffer. Bit alignment follows at +913. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {u t v : Registers} {m : RAM} {fuel n base : Nat}

theorem zstdLook (hit : Link.AtPC text domain s fuel (ZstdPC.block+825) u m)
    (count : (u 15+7)/8 = n) (small : u 15 < 2^30) (fits : base+n < 2^64)
    (stack : u 2+88 < 2^64) (slot : Mapped domain 8 (u 2+88))
    (ptr : readLE m 8 (u 2+88) = base) (bytes : Mapped domain n base) :
    ∃ k v, v 16 = readLE m (min n 8) (base+(n-8)) * 256^(8-n) ∧
      (∀ i, i ∉ [5,6,7,16,17,28,29,30] → v i = u i) ∧
      Link.AtPC text domain s (fuel+k) (ZstdPC.block+913) v m := by
  obtain ⟨limit,left,size,kept⟩ := lookCount.values small
  have branch := zstd_sequence_look.count rv u
  dsimp only at branch
  rw [limit,left] at branch
  by_cases short : n < 8
  · rw [if_pos (by omega)] at branch
    have ready := hit.then_tail verifier_image (by decide) branch
    obtain ⟨k,v,value,same,done⟩ := zstd_sequence_look.shortRun verifier_image ready
      (size.trans count) (by rw [left,count]) short fits stack slot ptr bytes
    rw [Nat.min_eq_left (by omega : n ≤ 8),Nat.sub_eq_zero_of_le (by omega : n ≤ 8),Nat.add_zero]
    exact ⟨4+k,v,value,kept.trans same,by rw [← Nat.add_assoc]; exact done⟩
  rw [if_neg (by omega)] at branch
  have ready := hit.then_tail verifier_image (by decide) branch
  obtain ⟨v,value,same,done⟩ := wideLook ready (size.trans count) (by omega) fits stack slot ptr bytes
  rw [Nat.min_eq_right (by omega : 8 ≤ n),Nat.sub_eq_zero_of_le (by omega : 8 ≤ n),
    Nat.pow_zero,Nat.mul_one,show base+(n-8) = base+n-8 by omega]
  exact ⟨29,v,value,kept.trans same,done⟩

theorem StartReady.look (ready : StartReady u t m v) (h : StartInput domain u t m)
    (ok : startExit u m = 825)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+825) v (startRAM u t m)) :
    let n := (startLeft u m+7)/8
    ∃ k r, r 16 = readLE m (min n 8) (startBase u m+(n-8)) * 256^(8-n) ∧
      (∀ i, i ∉ [5,6,7,16,17,28,29,30] → r i = v i) ∧
      Link.AtPC text domain s (fuel+k) (ZstdPC.block+913) r (startRAM u t m) := by
  have live : startSize u m ≠ 0 := by intro eq; rw [startExit,if_pos (.inl eq)] at ok; contradiction
  have nz : startByte u m ≠ 0 := by
    intro eq
    rw [startExit,if_pos (.inr (.inl eq))] at ok
    contradiction
  have byte : (startByte u m).log2 < 8 := (Nat.log2_lt nz).mpr (read_fits _ 1 _)
  have := h.size
  have := h.top
  have := h.fits 2
  have := h.above
  have := h.data
  have := h.range
  have frame : v 2 = sp u := (ready.same 2 (by decide)).trans h.stack
  have base : readLE (startRAM u t m) 8 (v 2+88) = startBase u m := by
    rw [frame,startRAM,if_neg live]
    exact read_store _ _ _ _ (read_fits _ 8 _)
  let n := (startLeft u m+7)/8
  have bound : n ≤ startSize u m := by unfold n startLeft; omega
  have count : (v 15+7)/8 = n := by rw [ready.left]
  have small : v 15 < 2^30 := by rw [ready.left,startLeft]; omega
  obtain ⟨k,r,value,same,done⟩ := zstdLook hit count small (by omega : startBase u m+n < 2^64)
    (by omega) (fun i lo hi => h.mapped i (by omega) (by omega)) base
    (fun i lo hi => h.mappedBytes i lo (by omega))
  have window : readLE (startRAM u t m) (min n 8) (startBase u m+(n-8)) =
      readLE m (min n 8) (startBase u m+(n-8)) := by
    exact read_same _ _ (fun i lo hi => startRAM.outside u t m i (by omega) (by omega) (by omega))
  rw [window] at value
  exact ⟨k,r,value,same,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
