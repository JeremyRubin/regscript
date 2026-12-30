import InputReservePreserve

/-! Share the debit and deque entry proofs between pooled and standalone
  verification. Only the outer return and balance source differ. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 180000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

open WalkBatch.Preflight

variable {p wire slots width stream env slot : Nat} {ticks : UInt32} {xs : List UInt8}

/-- The standalone call returns directly to the public caller. Its
    saved output pointer is live even if the caller declined a receipt. -/
structure Entry (domain : Nat → Prop) (s : Cpu) (r t : Registers) (a : RAM)
    (base pc p wire slots width stream env fuel : Nat) (xs bs : List UInt8)
    (ticks : UInt32) : Prop
    extends DequeEntry domain s (standaloneArgs r) t a base p wire slots width
      xs.length fuel bs ticks where
  layout : Layout domain base env p wire slots width bs dataAddress rodata a
  caller : Stack domain base (standaloneArgs r) pc a
  receipt : readLE a 8 (base+16) = r 14
  view : StreamView domain (dequeView t) a stream xs.length 0 xs
  host : ServiceFields domain (dequeView t) a env

def Entered (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
    (base pc p wire slots width stream env : Nat) (xs bs : List UInt8) (ticks : UInt32) :=
  if Compute.entry bs.length ≤ ticks.toNat then
    ∃ fuel t a, Entry domain s r t a base pc p wire slots width stream env fuel xs bs ticks ∧
      (∀ k, (k < base-160 ∨ base+464 ≤ k) → a k = m k)
  else Rejected domain s r m base pc

theorem Prepared.enter
    (paid : Prepared domain s r z base pc p wire xs.length bs.length cost)
    (setup : z = setupRAM m base p env stream xs.length wire bs.length)
    (fields : SetupFields z base p wire xs.length bs.length)
    (stack : Stack domain base (standaloneArgs r) pc m)
    (bounds : DirectBounds domain base pc r)
    (layout : Layout domain base env p wire slots width bs dataAddress rodata m)
    (input : StreamSource domain base m slot stream xs)
    (safe : xs.length ≠ 0 → OutsideInput base stream xs.length)
    (context : readLE m 8 (base+8) = env) (output : readLE m 8 (base+16) = r 14) :
    Entered domain s r m base pc p wire slots width stream env xs bs (4*cost).toUInt32 := by
  obtain ⟨k, u, a, hit, caller, fixed, balance, data, writes⟩ := paid
  have clear : SetupWrites base z m := setup.symm ▸ setupRAM.keep
  have space := writes.layout (layout.keep clear.frame)
  let ticks := (4*cost).toUInt32
  have fits : env < 2^64 := context ▸ read_fits m 8 _
  have table : readLE a 8 (base+88) = env := by
    rw [read_same _ _ (other := z) (fun i lo hi =>
      writes i (by omega) (by omega) (by omega) (by omega)), setup]
    simp (disch := omega) only [setupRAM, Verifier.read_disjoint, read_store]
  have next := caller.entry bounds.fits hit fixed balance data table space
  unfold Entered
  split
  · rename_i enough
    rw [if_pos enough] at next
    have machine := next.input.machine.trans next.machine
    have counters : StreamCounters (dequeView (debitRegs u inputBase wire bs.length))
        (debitRAM z base bs.length ticks) xs.length 0 := by
      constructor
      · rw [machine]
        exact (debitRAM.read 8 128 (by decide)).trans fields.length
      rw [machine]
      exact (debitRAM.read 8 136 (by decide)).trans fields.pos
    have envData := debitRAM.services (ticks := ticks) stack setup fits machine
    have same (i : Nat) (lo : i < base-160 ∨ base ≤ i)
        (hi : i < base+24 ∨ base+432 ≤ i) : debitRAM a base bs.length ticks i = m i :=
      (debitRAM.same (by omega)).trans
        ((writes i lo (by omega) (by omega) (by omega)).trans (clear i (by omega)))
    refine ⟨_, _, _, ⟨next, space.keep debitRAM.keep.frame,
      caller.keep (fun i lo hi => debitRAM.same (by omega)),
      (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans output,
      writes.streamView (input.debit setup machine counters) safe layout.room machine next.counters,
      writes.services envData machine⟩, ?_⟩
    exact fun i outside => same i (by omega) (by omega)
  rename_i short
  rw [if_neg short] at next
  obtain ⟨t, z, held, scratch, back⟩ :=
    input_debit.shortRun input_workspace verifier_image next caller fixed.price bounds.fits
      data.workspaceSlot space.resident
  have kept := caller.keep (a := z) (fun k lo hi => scratch k (by omega))
  obtain ⟨v, same, zero, done⟩ :=
    input_debit.rejectRun input_return verifier_image back kept held
  refine ⟨_, _, _, directPreserved same, zero, done, ?_⟩
  intro i outside
  exact (scratch i (by omega)).trans
    ((writes i (by omega) (by omega) (by omega) (by omega)).trans (clear i (by omega)))

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
