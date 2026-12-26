import InputStandalonePrefix
import InputWitnessRun

/-! In standalone mode the descriptor length determines both the size on
  the wire and the decoded size. Both annex shapes reach the same control
  check with the original standalone caller's registers saved. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {r w : Registers}
  {base pc len bytes total fuel : Nat} {refs : Pointers}
  {control : List UInt8} {annex : Option (List UInt8)}

structure DirectBounds (domain : Nat → Prop) (base pc : Nat) (r : Registers) : Prop where
  regs : ∀ i, r i < 2^64
  bounds : Verifier.Inputs (standaloneArgs r)
  top : base+464 = r 2
  stack : Mapped domain 464 base
  link : r 1 = address pc

theorem DirectBounds.fits (h : DirectBounds domain base pc r) (i : Nat) :
    standaloneArgs r i < 2^64 := by
  simp only [standaloneArgs, put]
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> exact h.regs _

structure DirectWitness (domain : Nat → Prop) (base : Nat) (r : Registers) (m : RAM)
    (refs : Pointers) (len bytes : Nat) (control : List UInt8) (annex : Option (List UInt8)) : Prop where
  args : PrefixData domain m (standaloneArgs r) refs.stream len refs.wire bytes (address refs.callback)
  third : WitnessItem domain m (r 12+32) refs.control control.length
  extra : AnnexItem domain m r refs.annex annex
  leaf : AuthSpan domain base refs.control control.length control m
  payload : AuthSpan domain base refs.annex (annex.getD []).length (annex.getD []) m
  items : r 12 + 16 * r 13 ≤ base ∨ base+464 ≤ r 12
  host : r 11 + 32 ≤ base ∨ base+464 ≤ r 11
  user : Mapped domain 8 (r 11)
  context : readLE m 8 (r 11) = refs.user

structure DirectSelection (domain : Nat → Prop) (s : Cpu) (base pc : Nat) (r w : Registers)
    (refs : Pointers) (total : Nat) (m : RAM) : Prop where
  hit : ∃ k, Link.AtPC text domain s k (inputBase+85) w m
  stack : Stack domain base (standaloneArgs r) pc m
  fixed : Fixed base (standaloneArgs r) w
  args : WitnessArgs (standaloneArgs r) w (address refs.callback)
  physical : w 29 = total

theorem DirectBounds.measure (h : DirectBounds domain base pc r)
    (ready : Ready s r (ptr 0)) (ram : Covers s m domain)
    (witness : DirectWitness domain base r (initial m (standaloneArgs r)) refs len bytes control annex)
    (small : physical len bytes control.length annex ≤ 4000000) :
    ∃ w a, FrameWrites base a (initial m (standaloneArgs r)) ∧
      DirectSelection domain s base pc r w refs (physical len bytes control.length annex) a := by
  have := itemSize.bounds bytes
  have size := small
  unfold physical at size
  have input : PrefixInput domain (initial m (standaloneArgs r)) (standaloneArgs r)
      refs.stream len refs.wire bytes (address refs.callback) :=
    ⟨witness.args, by omega, by omega, by change 0 ≤ 4000000; decide⟩
  obtain ⟨_, w, pos, args⟩ :=
    standalone_prefix.priced verifier_image input_prefix ready ram h.bounds input
  have step := count_code.run verifier_image pos args h.fits (pc := pc) h.link
    h.stack h.top input.partial input.decoded
  unfold physical at small ⊢
  dsimp only at step
  rw [if_neg (by omega)] at step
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
  cases annex with
  | none =>
    have len3 : t 13 = 3 := count.trans witness.extra.1
    rw [show annexCost none = 0 from rfl, Nat.add_zero] at small ⊢
    obtain ⟨k, u, next, kept, args, total⟩ := input_loop.three verifier_image hit live high cap
      len3 slot (by change t 29 + _ ≤ _; omega)
    rw [sum] at total
    exact ⟨u, a, same, ⟨k, next⟩, stack, kept, fields.keep args, total⟩
  | some data =>
    have len4 : t 13 = 4 := count.trans witness.extra.1
    have last : WitnessItem domain a (t 12+48) refs.annex data.length := by
      rw [items]
      exact witness.extra.2.keep fun k lo hi => same k (by omega)
    rw [show annexCost (some data) = itemSize data.length from rfl] at small ⊢
    obtain ⟨k, u, next, kept, args, total⟩ := input_loop.four verifier_image hit live high cap
      len4 slot last (by change t 29 + _ + _ ≤ _; omega)
    rw [sum] at total
    exact ⟨u, a, same, ⟨k, next⟩, stack, kept, fields.keep args, total⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
