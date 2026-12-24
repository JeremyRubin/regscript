import WalkDequeMemory

/-! Derive the header and early-return premises in the installed
  memory directly from the caller's stack and machine. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace : Nat}
  {program : List UInt8} {work : Work}

theorem DequeInput.header (input : DequeInput domain v caller pc m program addr bytes work workspace) :
    HeaderMemory domain v (dequeInstalled v caller m) program (caller 11) addr bytes work workspace := by
  have := input.top
  have := input.machine
  have := input.high
  have := input.wireSafe.2
  have := input.constants.1
  have := input.constants.2
  have := input.fits 2
  have source := input.source.keepImages (a := dequeInstalled v caller m)
    input.wireSafe.keep input.constants.keep
  refine ⟨source, ?_, by omega, by omega, by omega,
    ⟨⟨input.region (by decide), ?_⟩, ⟨input.region (by decide), ?_⟩⟩,
    ⟨input.region (offset := 0) (by decide), ?_⟩, input.space,
    ⟨input.region (by decide), read_store _ _ _ _ ?_⟩,
    input.empty _ 4 (by omega) (by omega), input.empty _ 4 (by omega) (by omega),
    input.empty _ 4 (by omega) (by omega), input.empty _ 1 (by omega) (by omega),
    input.empty _ 8 (by omega) (by omega)⟩
  · unfold OutsideFields; omega
  · exact (read_same _ _ (fun k lo hi => input.keepMachine (by omega) (by omega))).trans
      (by rw [input.machine]; exact input.spent)
  · exact (read_same _ _ (fun k lo hi => input.keepMachine (by omega) (by omega))).trans
      (by rw [input.machine]; exact input.balance)
  · exact (read_same _ _ (fun k lo hi => input.keepMachine (by omega) (by omega))).trans
      (by rw [input.machine]; exact input.pointer)
  unfold poolBase
  change v 2+8184 < 2^64
  omega

theorem DequeCaller.frame (args : DequeCaller domain v caller pc) (regs : PoolSetup v caller t) (m : RAM) :
    DequeFrame domain v t caller pc (dequeInstalled v caller m) := by
  refine ⟨regs.sp, args.top, args.fits 2, args.link, regs.fixed, ?_⟩
  intro x mem
  have := args.low
  have := dequeSlots.inside x mem
  have saved := Link.saved_words (base := v 2+20544) (m := m) args.fits dequeSlots.inside
    (by decide +kernel) x mem
  exact ⟨fun k lo hi => args.stack k (by omega) (by omega),
    (read_same _ _ (fun k lo hi => args.keepSaved (by omega) (by omega))).trans saved⟩

theorem DequeCaller.table (args : DequeCaller domain v caller pc) (regs : PoolSetup v caller t)
    (hit : Link.AtPC text domain s fuel site t m) : TableArgs domain v t := by
  refine ⟨⟨?_, regs.sp, regs.machine, args.state⟩, args.walk, ?_⟩
  · intro k
    by_cases physical : 0 < k ∧ k < 32
    · obtain ⟨_, _, entry, _⟩ := hit
      obtain ⟨word, eq, _⟩ := entry.gprs ⟨k-1, by omega⟩
      change word.toNat = t (k-1+1) at eq
      rw [Nat.sub_add_cancel physical.1] at eq
      rw [← eq]
      exact word.isLt
    rw [regs.fixed k (by simp [volatile]; omega) (by omega) (by simp [dequeSlots]; omega)]
    exact args.fits k
  rw [regs.base, args.state]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
