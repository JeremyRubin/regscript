import InputStreamPayload
import InputWitness

/-! Carry the first witness item through the pooled clears and spills.
  An empty stream never needs a mapped byte or disjoint storage. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r v : Registers}
  {base p wire env slot stream slots width : Nat} {ticks : UInt32}
  {program xs : List UInt8}

structure StreamSource (domain : Nat → Prop) (base : Nat) (m : RAM)
    (slot stream : Nat) (xs : List UInt8) : Prop where
  first : WitnessItem domain m slot stream xs.length
  apart : slot+16 ≤ base ∨ base+496 ≤ slot
  payload : StreamPayload domain m stream xs
  safe : xs.length ≠ 0 → stream+xs.length ≤ base ∨ base+496 ≤ stream

theorem Witness.streamSource {refs : Pointers} {n : Nat} {control : List UInt8}
    {annex : Option (List UInt8)}
    (input : Witness domain base r m refs xs.length n control annex ticks)
    (payload : StreamPayload domain m refs.stream xs)
    (stable : xs.length ≠ 0 → StableInput r base refs.stream xs.length)
    (top : base+496 = frame r) (same : FrameWrites base a (initialized m r)) :
    StreamSource domain base a (r 12) refs.stream xs := by
  have := input.extra.count
  have := input.arraySafe.stack
  refine ⟨(input.keep top same).first, by omega,
    payload.keep (fun k lo hi => (stable (by omega)).keep top same k lo hi), ?_⟩
  intro live
  have := (stable live).stack
  omega

theorem StreamSource.keep (input : StreamSource domain base m slot stream xs)
    (same : FrameWrites base a m) : StreamSource domain base a slot stream xs := by
  have := input.apart
  refine { input with
    first := input.first.keep (fun k lo hi => same k (by omega))
    payload := input.payload.keep ?_ }
  intro k lo hi
  have := input.safe (by omega)
  exact same k (by omega)

theorem setupRAM.streamPointer {len size : Nat} (fits : stream < 2^64) :
    readLE (setupRAM m base p env stream len wire size ticks) 8 (base+104) = stream := by
  simp (disch := omega) only [setupRAM, machineRAM, Verifier.read_disjoint, read_store]

/-- Setup writes Machine.stream.bytes.data at frame offset 104. The
    subsequent program debit writes only the first two receipt words. -/
theorem StreamSource.debit {size : Nat}
    (input : StreamSource domain base m slot stream xs)
    (eq : a = setupRAM m base p env stream xs.length wire size ticks)
    (machine : v 10 = base+64)
    (counters : StreamCounters v (debitRAM a base size ticks) xs.length 0) :
    StreamView domain v (debitRAM a base size ticks) stream xs.length 0 xs := by
  subst a
  have fit : stream < 2^64 := input.first.data ▸ read_fits m 8 _
  refine ⟨counters, ?_, input.first.live, (Nat.zero_add _).symm, ?_⟩
  · rw [machine, show base+64+40 = base+104 by omega, debitRAM.read 8 104 (by decide)]
    exact setupRAM.streamPointer fit
  exact (input.keep (debitRAM.keep.trans setupRAM.keep).frame).payload

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
