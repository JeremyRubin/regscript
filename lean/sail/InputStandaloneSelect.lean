import InputStandaloneWitness
import InputStandaloneAuth
import InputAuthLeaf
import InputAuthLeafLinked

/-! On the standalone entry the authentication callback receives the
  selected control and annex spans and the same size used for pricing. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {r w : Registers}
  {base pc len bytes total fuel : Nat} {refs : Pointers}
  {control : List UInt8} {annex : Option (List UInt8)}

structure DirectControl (domain : Nat → Prop) (s : Cpu) (base pc : Nat) (r w : Registers)
    (refs : Pointers) (len bytes : Nat) (control : List UInt8) (annex : Option (List UInt8))
    (m : RAM) : Prop where
  hit : ∃ k, Link.AtPC text domain s k (inputBase+105) w m
  stack : Stack domain base (standaloneArgs r) pc m
  fixed : Fixed base (standaloneArgs r) w
  workspace : w 10 = r 10
  verifier : w 11 = r 11
  items : w 12 = r 12
  pool : w 15 = 0
  output : w 16 = r 14
  auth : w 28 = address refs.callback
  sum : w 29 = physical len bytes control.length annex
  program : readLE m 8 (base+432) = refs.wire
  length : readLE m 8 (base+440) = bytes
  leaf : w 5 = refs.control
  size : w 14 = control.length
  extra : w 7 = refs.annex
  annexLen : w 6 = (annex.getD []).length

theorem DirectSelection.select
    (h : DirectSelection domain s base pc r w refs (Input.physical len bytes control.length annex) a)
    (input : DirectWitness domain base r m refs len bytes control annex)
    (same : FrameWrites base a m) (valid : annexOK annex = true) :
    ∃ t z, FrameWrites base z m ∧ DirectControl domain s base pc r t refs len bytes control annex z := by
  obtain ⟨_, pos⟩ := h.hit
  have items : w 12 = r 12 := h.args.items
  have count : w 13 = r 13 := h.args.count
  have := input.items
  have := input.extra.count
  have item : WitnessItem domain m (r 12+16) refs.wire bytes := input.args.program
  have second : WitnessItem domain a (w 12+16) refs.wire bytes := by
    rw [items]
    exact item.keep fun k lo hi => same k (by omega)
  have third : WitnessItem domain a (w 12+32) refs.control control.length := by
    rw [items]
    exact input.third.keep fun k lo hi => same k (by omega)
  have read := select_code.fetch verifier_image pos h.stack h.fixed second third
  have saved : FrameWrites base (spanRAM a base refs.wire bytes) m := spanRAM.keep.trans same
  have stack := h.stack.keep (a := spanRAM a base refs.wire bytes) fun k lo _ => spanRAM.same (by omega)
  have live := h.fixed.spans rv refs.wire bytes refs.control control.length
  obtain ⟨pointer, length⟩ := spanRAM.words second base
  cases annex with
  | none =>
    have count3 : r 13 = 3 := input.extra.1
    have null : refs.annex = 0 := input.extra.2
    rw [if_pos (by omega)] at read
    have done := read.then_tail verifier_image (by decide) (select_code.absent rv _)
    have fixed := (live.write 7 0 (by decide)).write 6 0 (by decide)
    exact ⟨_, _, saved, ⟨_, done⟩, stack, fixed, h.args.workspace, h.args.verifier, items,
      h.args.pool, h.args.output, h.args.auth, h.physical, pointer, length, rfl, rfl, null.symm, rfl⟩
  | some data =>
    have count4 : r 13 = 4 := input.extra.1
    rw [if_neg (by omega)] at read
    let t := spans rv w refs.wire bytes refs.control control.length
    have last : WitnessItem domain (spanRAM a base refs.wire bytes) (t 12+48) refs.annex data.length := by
      have : t 12 = r 12 := items
      rw [this]
      exact input.extra.2.keep fun i lo hi => saved i (by omega)
    have next := select_code.annex verifier_image read live last (input.payload.keep saved)
    simp only [annexOK, Option.all_some, beq_iff_eq] at valid
    rw [if_pos valid] at next
    have fixed := (live.write 6 data.length (by decide)).tagged refs.annex 0x50
    exact ⟨_, _, saved, ⟨_, next⟩, stack, fixed, h.args.workspace, h.args.verifier, items,
      h.args.pool, h.args.output, h.args.auth, h.physical, pointer, length, rfl, rfl, rfl, rfl⟩

theorem DirectControl.authenticate
    (site : DirectControl domain s base pc r w refs len bytes control annex a)
    (input : DirectWitness domain base r m refs len bytes control annex)
    (same : FrameWrites base a m)
    (small : physical len bytes control.length annex ≤ 4000000)
    (bound : control.length ≤ 4097) (size : control.length % 32 = 1)
    (head : control.head? = some 0xdb) (outside : code.length ≤ refs.callback) :
    let t := declaredRegs w
    let z := authRAM a base t
    AuthWrites base z a ∧ SavedArgs z base t refs.wire bytes ∧
      ThroughAuth text domain s z t inputBase refs.callback refs.user refs.wire bytes
        (fun ok back => ∃ u, AuthReturn domain base inputBase (standaloneArgs r) z refs.wire ok back u) := by
  obtain ⟨_, hit⟩ := site.hit
  obtain ⟨mapped, tag⟩ := (input.leaf.keep same).declared head
  rw [← site.leaf] at mapped tag
  obtain ⟨next, fixed⟩ := input_auth_leaf.run verifier_image hit site.fixed
    (site.size ▸ bound) (site.size ▸ size) mapped tag
  have := input.host
  have host : declaredRegs w 11 = r 11 := site.verifier
  have args : AuthData domain base (declaredRegs w) a refs.callback refs.user refs.wire bytes := by
    refine ⟨Nat.le_trans (Nat.le_of_eq site.sum) small, site.program, site.length, ?_, ?_, ?_, ?_, site.auth⟩
    · rw [host]; exact input.user
    · omega
    · rw [host]; exact (read_same 8 _ fun k lo hi => same k (by omega)).trans input.context
    rw [host]
    have target : readLE m 8 (r 11+24) = address refs.callback := input.args.auth
    exact (read_same 8 _ fun k lo hi => same k (by omega)).trans (target.trans site.auth.symm)
  exact input_auth.standalone input_no_pool verifier_image next site.stack fixed args site.pool outside

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
