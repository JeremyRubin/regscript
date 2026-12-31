import VerifierFetch
import Zstd.Sequence.FinalVerifier
import ZstdBlockVerifier
import ZstdBlockReturn
import ZstdEmitVerifier
import ZstdEmitEntry

/-! The terminal sequence rejects unconsumed bits or calls emit_literals
    with the current descriptor. An empty suffix still executes that
    function's prologue and epilogue but never reads an output byte. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {u t r : Registers} {m a : RAM} {fuel pc n : Nat}

namespace Emit

theorem zstdEmitEmpty (hit : Link.AtPC text domain s fuel ZstdPC.emit t a)
    (fits : ∀ i, t i < 2^64) (link : t 1 = address pc) (empty : t 13 = 0)
    (room : 112 ≤ t 2) (mapped : Mapped domain 112 (sp t)) :
    ∃ r, Preserved t r ∧ r 10 = 1 ∧ Link.AtPC text domain s (fuel+32) pc r (saved t a) := by
  have top : sp t+112 = t 2 := Nat.sub_add_cancel room
  have := fits 2
  let w := put (put t 2 (sp t)) 20 1
  have entered : Link.AtPC text domain s (fuel+16) (ZstdPC.emit+360) w (saved t a) := by
    have move : rv.plus (t 2) (2^64-112) = sp t := by
      change (t 2+(2^64-112)) % 2^64 = _
      omega
    apply hit.then_segment verifier_image (by decide)
    rw [← Verifier.code,zstd_emit_entry.enter,move]
    dsimp only
    rw [if_pos empty]
    apply Link.Reaches.save (size := 112) (by omega) inside
    exact Link.Reaches.tail _ _ _ _
  have result := entered.then_tail verifier_image (by decide) (zstd_emit_return.result _ _)
  have spEq : put w 10 (rv.plus (w 20) 0) 2 = sp t := rfl
  apply zstd_emit_return.pop.run verifier_image result (by rw [spEq,top]) (fits 2) link
    (by decide) (by decide) (by decide)
  · intro i quiet other free
    have ne : i ≠ 20 := by simp [slots] at free; omega
    exact (Preserved.put_reg w 10 _ rfl i quiet).trans (by simp [w,put,other,ne])
  intro x mem
  rw [spEq]
  have := inside x mem
  exact ⟨inside x mem,fun i lo hi => mapped i (by omega) (by omega),
    Link.saved_words (size := 112) fits inside (by decide) x mem⟩

end Emit

namespace Block

structure FinalCall (u t : Registers) (n : Nat) : Prop extends Fixed u t where
  link : t 1 = address (ZstdPC.block+250)
  state : t 10 = u 10
  output : t 11 = u 13
  literals : t 12 = sp u+96
  count : t 13 = n

theorem FinalCall.regs (call : FinalCall u t n) (stack : Stack domain u)
    (hit : Link.AtPC text domain s fuel ZstdPC.emit t a) : ∀ i, t i < 2^64 := by
  obtain ⟨_,_,ready,_⟩ := hit
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨word,val,_⟩ := ready.gprs ⟨i-1,by omega⟩
    change word.toNat = t (i-1+1) at val
    rw [Nat.sub_add_cancel physical.1] at val
    rw [← val]; exact word.isLt
  rw [call.kept i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)]
  exact stack.fits i

theorem zstdFinalReject (hit : Link.AtPC text domain s fuel (ZstdPC.block+1480) t a)
    (stack : Stack domain u) (link : u 1 = address pc) (fixed : Fixed u t)
    (spills : ∀ i, sp u+744 ≤ i → i < u 2 → a i = saved u m i) (extra : t 31 ≠ 0) :
    ∃ r, Preserved u r ∧ r 10 = 0 ∧ Link.AtPC text domain s (fuel+18) pc r a := by
  have step := zstd_sequence_final.check rv t
  rw [if_pos extra] at step
  have failed := hit.then_tail verifier_image (by decide) step
  have pop := failed.then_tail verifier_image (by decide) (zstd_block_return.reject _ _)
  exact zstd_block_return.finish verifier_image stack link pop
    (fixed.keep (Preserved.put_reg _ 11 _ rfl)) (show 0 < 2^64 by decide) spills

theorem zstdFinalEmit (hit : Link.AtPC text domain s fuel (ZstdPC.block+1480) t a)
    (stack : Stack domain u) (fixed : Fixed u t) (empty : t 31 = 0)
    (state : t 18 = u 10) (output : t 8 = u 13)
    (count : readLE a 4 (sp u+108) = n) (small : n < 2^31) :
    ∃ r, FinalCall u r n ∧ Link.AtPC text domain s (fuel+8) ZstdPC.emit r a := by
  have step := zstd_sequence_final.check rv t
  rw [if_neg (fun ne => ne empty)] at step
  have suffix := hit.then_tail verifier_image (by decide) step
  have := stack.top
  have := stack.fits 2
  let v := put (put (put (put t 13 n) 12 (sp u+96)) 10 (u 10)) 11 (u 13)
  have args : Link.AtPC text domain s (fuel+6) (ZstdPC.block+248) v a := by
    apply suffix.then_segment verifier_image (k := 5) (by decide)
    rw [← Verifier.code,zstd_sequence_final.prepare,fixed.stack,
      show rv.plus (sp u) 108 = sp u+108 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => stack.mapped i (by omega) (by omega)) count ?_
    dsimp only
    rw [state, output, show rv.signed 32 n = n from if_pos small,
      show rv.plus (sp u) 96 = sp u+96 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (u 10) 0 = u 10 from Nat.mod_eq_of_lt (stack.fits 10),
      show rv.plus (u 13) 0 = u 13 from Nat.mod_eq_of_lt (stack.fits 13)]
    exact Link.Reaches.tail _ _ _ _
  have called := args.then_tail verifier_image (by decide) (Replay.direct_call zstd_block_sequence.call _)
  refine ⟨put v 1 (address (ZstdPC.block+250)),⟨?_,rfl,rfl,rfl,rfl,rfl⟩,called⟩
  have same : Fixed u v := (((fixed.put (i := 13) (by decide) (by decide) n).put (i := 12)
    (by decide) (by decide) _).put (i := 10) (by decide) (by decide) _).put (i := 11)
      (by decide) (by decide) _
  exact same.put (i := 1) (by decide) (by decide) _

theorem zstdFinalAfterEmit (hit : Link.AtPC text domain s fuel (ZstdPC.block+250) t a)
    (stack : Stack domain u) (link : u 1 = address pc) (fixed : Fixed u t)
    (spills : ∀ i, sp u+744 ≤ i → i < u 2 → a i = saved u m i) :
    ∃ r, Preserved u r ∧ r 10 = t 10 ∧ Link.AtPC text domain s (fuel+18) pc r a := by
  have fits : t 10 < 2^64 := by
    obtain ⟨_,_,ready,_⟩ := hit
    obtain ⟨word,val,_⟩ := ready.gprs ⟨9,by decide⟩
    change word.toNat = t 10 at val
    rw [← val]; exact word.isLt
  have step := zstd_block_sequence.done rv t
  rw [show rv.plus (t 10) 0 = t 10 from Nat.mod_eq_of_lt fits] at step
  have pop := hit.then_tail verifier_image (by decide) step
  exact zstd_block_return.finish verifier_image stack link pop
    (fixed.keep (Preserved.put_reg _ 11 _ rfl)) fits spills

theorem zstdFinalEmpty (hit : Link.AtPC text domain s fuel (ZstdPC.block+1480) t a)
    (stack : Stack domain u) (link : u 1 = address pc) (fixed : Fixed u t)
    (spills : ∀ i, sp u+744 ≤ i → i < u 2 → a i = saved u m i)
    (empty : t 31 = 0) (state : t 18 = u 10) (output : t 8 = u 13)
    (count : readLE a 4 (sp u+108) = 0) (space : 112 ≤ sp u)
    (mapped : Mapped domain 112 (sp u-112)) :
    ∃ r z, Preserved u r ∧ r 10 = 1 ∧
      (∀ i, i < sp u-112 ∨ sp u ≤ i → z i = a i) ∧
      Link.AtPC text domain s (fuel+58) pc r z := by
  obtain ⟨v,call,entered⟩ := zstdFinalEmit hit stack fixed empty state output count (by decide)
  obtain ⟨b,same,one,back⟩ := Emit.zstdEmitEmpty entered (call.regs stack entered) call.link
    call.count (by rw [call.stack]; exact space) (by rw [Emit.sp,call.stack]; exact mapped)
  have outside (i : Nat) (away : i < sp u-112 ∨ sp u ≤ i) : Emit.saved v a i = a i := by
    apply Spill.untouched_byte
    intro x mem
    have := Emit.inside x mem
    rw [Emit.sp,call.stack]
    omega
  obtain ⟨r,kept,result,returned⟩ :=
    zstdFinalAfterEmit back stack link (call.toFixed.keep same) (m := m)
      (fun i lo hi => (outside i (by omega)).trans (spills i lo hi))
  exact ⟨r,_,kept,result.trans one,outside,returned⟩

end Block

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
