import InputWitnessMemory
import InputStreamSetup

/-! Memory supplied by the pooled caller. The length in descriptor
  one is the decoded length. The wire length arrives separately in a4. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Pointers where
  stream : Nat
  wire : Nat
  control : Nat
  annex : Nat
  user : Nat
  callback : Nat

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w t r : Registers}
  {base callback stream len wire bytes c n p k fuel total : Nat}
variable {annex : Option (List UInt8)}
variable {control : List UInt8} {ticks : UInt32} {refs : Pointers}

structure Witness (domain : Nat → Prop) (base : Nat) (r : Registers) (m : RAM) (refs : Pointers)
    (len bytes : Nat) (control : List UInt8) (annex : Option (List UInt8)) (ticks : UInt32) : Prop where
  workspace : r 10 ≠ 0
  verifier : r 11 ≠ 0
  items : r 12 ≠ 0
  nonnull : address refs.callback ≠ 0
  host : Mapped domain 32 (r 11)
  context : readLE m 8 (r 11) = refs.user
  target : readLE m 8 (r 11+24) = address refs.callback
  pool : Mapped domain 4 (r 15)
  balance : readLE m 4 (r 15) = ticks.toNat
  first : WitnessItem domain m (r 12) refs.stream len
  program : WitnessItem domain m (r 12+16) refs.wire bytes
  third : WitnessItem domain m (r 12+32) refs.control control.length
  extra : AnnexItem domain m r refs.annex annex
  leaf : AuthSpan domain base refs.control control.length control m
  payload : AuthSpan domain base refs.annex (annex.getD []).length (annex.getD []) m
  arraySafe : StableInput r base (r 12) (16 * r 13)
  hostSafe : StableInput r base (r 11) 32
  balanceSafe : StableInput r base (r 15) 4
  leafSafe : StableInput r base refs.control control.length
  annexSafe : StableInput r base refs.annex (annex.getD []).length

theorem Witness.keep (h : Witness domain base r m refs len bytes control annex ticks)
    (top : base+496 = frame r) (same : FrameWrites base a (initialized m r)) :
    Witness domain base r a refs len bytes control annex ticks := by
  have := h.extra.count
  refine { h with
    context := (h.hostSafe.read top same (r 11) 8 (by omega) (by omega)).trans h.context
    target := (h.hostSafe.read top same (r 11+24) 8 (by omega) (by omega)).trans h.target
    balance := (h.balanceSafe.read top same (r 15) 4 (by omega) (by omega)).trans h.balance
    first := h.arraySafe.item top same (by omega) (by omega) h.first
    program := h.arraySafe.item top same (by omega) (by omega) h.program
    third := h.arraySafe.item top same (by omega) (by omega) h.third
    extra := h.extra.keep h.arraySafe top same
    leaf := h.leafSafe.span top same h.leaf
    payload := h.annexSafe.span top same h.payload }

theorem Witness.prefix (h : Witness domain base r m refs len bytes control annex ticks)
    (streamFits : 1 + itemSize len ≤ 4000000)
    (decoded : bytes ≤ 4000000) (sent : r 14 ≤ 4000000) :
    PrefixInput domain m (args r) refs.stream len refs.wire bytes (address refs.callback) :=
  ⟨h.workspace, h.verifier, h.items, h.extra.count,
    fun k lo hi => h.host k (by change r 11+24 ≤ k at lo; omega) hi,
    h.target, h.nonnull, h.first, h.program, streamFits, decoded, sent⟩

theorem Witness.streamSource {xs : List UInt8}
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

theorem Witness.auth (h : Witness domain base r m refs len bytes control annex ticks)
    (site : AtControl domain s base r w (address refs.callback) total refs.wire bytes
      refs.control control.length refs.annex (annex.getD []).length m)
    (provided : r 15 ≠ 0) (bound : total ≤ 4000000) :
    AuthInput domain base (declaredRegs w) m refs.callback refs.user refs.wire bytes ticks := by
  have := h.hostSafe.stack
  have := h.balanceSafe.stack
  have pool : declaredRegs w 15 = r 15 := site.pool
  have host : declaredRegs w 11 = r 11 := site.verifier
  refine ⟨rfl, Nat.le_trans (Nat.le_of_eq site.sum) bound, site.program, site.length, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, site.auth⟩
  · rw [pool]
    exact provided
  · rw [pool]; exact h.pool
  · omega
  · rw [pool]; exact h.balance
  · rw [host]; exact fun k lo hi => h.host k lo (by omega)
  · omega
  · rw [host]; exact h.context
  rw [host]; exact h.target.trans site.auth.symm

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
