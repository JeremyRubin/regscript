import InputReserveAnswer
import InputPrefixRejectGate

/-! Reject an oversize direct input at the first failing descriptor,
  subtotal or remaining item. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

variable {bytes : Nat} {refs : Pointers} {control : List UInt8} {annex : Option (List UInt8)}

theorem rejected
    (hit : Link.AtPC text domain s fuel (inputBase+193) w m)
    (stack : Stack domain base (standaloneArgs r) pc m)
    (fixed : Fixed base (standaloneArgs r) w) :
    Rejected domain s r m base pc := by
  obtain ⟨u, same, bit, done⟩ :=
    input_debit.rejectRun input_return verifier_image hit stack fixed
  exact ⟨_, u, m, directPreserved same, bit, done, fun _ _ => rfl⟩

theorem oversize
    (h : DirectBounds domain base pc r)
    (ready : Ready s r (ptr 0)) (ram : Covers s m domain)
    (witness : DirectWitness domain base r (initial m (standaloneArgs r)) refs len bytes control annex)
    (large : ¬ physical len bytes control.length annex ≤ 4000000) :
    Rejected domain s r (initial m (standaloneArgs r)) base pc := by
  by_cases sizes : 1 + itemSize len ≤ 4000000 ∧ bytes ≤ 4000000
  case neg =>
    obtain ⟨_, enter, start, covered⟩ :=
      standalone_prefix.wrapper verifier_image ready ram (h.regs 14)
    have data := witness.args
    obtain ⟨k, t, ⟨cpu, run, atFail, mem⟩, live⟩ :=
      input_prefix.rejectSizes verifier_image start covered h.bounds data.workspace data.verifier
        data.count data.items data.slot data.auth data.nonnull
        (fun high => (by change 4000000 < 0 at high; omega)) (h.fits 14) data.first data.program
        (fun all => sizes ⟨all.1, all.2.1⟩)
    have hit : Link.AtPC text domain s (5+k) (inputBase+100) t
        (initial m (standaloneArgs r)) := ⟨cpu, enter.append run, atFail, mem⟩
    obtain ⟨_, done, same, zero⟩ :=
      input_prefix_reject.run verifier_image hit live (pc := pc) h.link (h.fits 1)
    exact ⟨_, _, _, directPreserved same, zero, done, fun _ _ => rfl⟩
  have input : PrefixInput domain (initial m (standaloneArgs r)) (standaloneArgs r)
      refs.stream len refs.wire bytes (address refs.callback) :=
    ⟨witness.args, sizes.1, sizes.2, by change 0 ≤ 4000000; decide⟩
  obtain ⟨_, w, pos, args⟩ :=
    standalone_prefix.priced verifier_image input_prefix ready ram h.bounds input
  have step := count_code.run verifier_image pos args h.fits (pc := pc) h.link
    h.stack h.top sizes.1 sizes.2
  unfold physical at large
  dsimp only at step
  split at step
  · obtain ⟨_, _, hit, kept⟩ := step
    obtain ⟨_, done, same, zero⟩ :=
      input_prefix_reject.run verifier_image hit kept (pc := pc) h.link (h.fits 1)
    exact ⟨_, _, _, directPreserved same, zero, done, fun _ _ => rfl⟩
  obtain ⟨stack, live, fields, high, cap, sum, _, hit⟩ := step
  let v := subtotalRegs w bytes
  let t := pushed rv v
  let a := spillRAM (initial m (standaloneArgs r)) base v
  have same : FrameWrites base a (initial m (standaloneArgs r)) := spillRAM.keep
  have items : t 12 = r 12 := fields.items
  have count : t 13 = r 13 := fields.count
  have size : t 29 = 1 + itemSize len + itemSize bytes := sum
  have := witness.items
  have := witness.extra.count
  have slot : WitnessItem domain a (t 12+32) refs.control control.length := by
    rw [items]
    exact witness.third.keep fun k lo hi => same k (by omega)
  by_cases ok : t 29 + itemSize control.length ≤ 4000000
  · cases annex with
    | none => rw [show annexCost none = 0 from rfl] at large; omega
    | some data =>
      have len4 : t 13 = 4 := count.trans witness.extra.1
      have last : WitnessItem domain a (t 12+48) refs.annex data.length := by
        rw [items]
        exact witness.extra.2.keep fun k lo hi => same k (by omega)
      rw [show annexCost (some data) = itemSize data.length from rfl] at large
      have bad : BadItem domain a (t 12+48) (t 29 + itemSize control.length) data.length :=
        ⟨last.mapped, last.room, last.length, .inr (.inr (by omega))⟩
      obtain ⟨_, _, out, held⟩ := input_loop.rejectAnnex verifier_image hit live
        high cap len4 slot ok bad
      exact (rejected out stack held).keep same
  have bad : BadItem domain a (t 12+32) (t 29) control.length :=
    ⟨slot.mapped, slot.room, slot.length, .inr (.inr (by omega))⟩
  obtain ⟨_, _, out, held⟩ := input_loop.rejectControl verifier_image hit live high cap
    (by change t 13 = 3 ∨ t 13 = 4; omega) (by change t 29 ≤ _; omega) bad
  exact (rejected out stack held).keep same

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
