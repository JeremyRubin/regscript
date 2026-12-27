import InputReserveOversize

/-! A bad control or malformed annex returns before the host call.
  The optional receipt remains clear even when descriptors were saved. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

variable {bytes : Nat} {refs : Pointers} {control : List UInt8} {annex : Option (List UInt8)}

private theorem badAnnex {data : List UInt8}
    (h : DirectSelection domain s base pc r w refs total a)
    (input : DirectWitness domain base r m refs len bytes control (some data))
    (same : FrameWrites base a m) (bad : data.head? ≠ some 0x50) :
    Rejected domain s r m base pc := by
  obtain ⟨_, pos⟩ := h.hit
  have items : w 12 = r 12 := h.args.items
  have count : w 13 = 4 := h.args.count.trans input.extra.1
  have := input.items
  have := input.extra.1
  have item : WitnessItem domain m (r 12+16) refs.wire bytes := input.args.program
  have second : WitnessItem domain a (w 12+16) refs.wire bytes := by
    rw [items]
    exact item.keep fun k lo hi => same k (by omega)
  have third : WitnessItem domain a (w 12+32) refs.control control.length := by
    rw [items]
    exact input.third.keep fun k lo hi => same k (by omega)
  have read := select_code.fetch verifier_image pos h.stack h.fixed second third
  rw [if_neg (by omega)] at read
  have saved : FrameWrites base (spanRAM a base refs.wire bytes) m := spanRAM.keep.trans same
  have live := h.fixed.spans rv refs.wire bytes refs.control control.length
  let t := spans rv w refs.wire bytes refs.control control.length
  have last : WitnessItem domain (spanRAM a base refs.wire bytes) (t 12+48) refs.annex data.length := by
    have : t 12 = r 12 := items
    rw [this]
    exact input.extra.2.keep fun i lo hi => saved i (by omega)
  have next := select_code.annex verifier_image read live last (input.payload.keep saved)
  rw [if_neg bad] at next
  obtain ⟨_, _, hit, held⟩ := next
  have stack := h.stack.keep (a := spanRAM a base refs.wire bytes) fun k lo _ => spanRAM.same (by omega)
  exact (rejected hit stack held).keep saved

private theorem badControl
    (site : DirectControl domain s base pc r w refs len bytes control annex a)
    (span : AuthSpan domain base refs.control control.length control a)
    (bad : ¬ (control.length ≤ 4097 ∧ control.length % 32 = 1 ∧ control.head? = some 0xdb)) :
    Rejected domain s r a base pc := by
  obtain ⟨_, hit⟩ := site.hit
  have exit : ControlRejected text domain s base inputBase (standaloneArgs r) a := by
    by_cases shape : w 14 ≤ 4097 ∧ w 14 % 32 = 1
    · have size := site.size
      have first : 0 < control.length := by omega
      have mapped : Mapped domain 1 (w 5) := by
        rw [site.leaf]
        exact fun k lo hi => span.mapped k lo (by omega)
      apply input_auth_leaf.badTag input_debit verifier_image hit site.fixed shape.1 shape.2 mapped
      intro same
      rw [site.leaf] at same
      have byte : control[0]? = some control[0] := List.getElem?_eq_getElem first
      have tag := span.bytes 0 _ byte
      have value : control[0] = 0xdb := UInt8.toNat_inj.mp (tag.symm.trans same)
      apply bad
      exact ⟨by omega, by omega, by rw [List.head?_eq_getElem?, byte, value]⟩
    exact input_auth_leaf.badLength verifier_image hit site.fixed shape
  obtain ⟨_, _, reached, live, zero⟩ := exit
  obtain ⟨_, same, bit, done⟩ :=
    input_return.run verifier_image reached site.stack live (ok := false) zero
  exact ⟨_, _, _, directPreserved same, bit, done, fun _ _ => rfl⟩

theorem invalid
    (h : DirectBounds domain base pc r)
    (ready : Ready s r (ptr 0)) (ram : Covers s m domain)
    (input : DirectWitness domain base r (initial m (standaloneArgs r)) refs len bytes control annex)
    (fail : ¬ (physical len bytes control.length annex ≤ 4000000 ∧ annexOK annex = true ∧
      control.length ≤ 4097 ∧ control.length % 32 = 1 ∧ control.head? = some 0xdb)) :
    Rejected domain s r (initial m (standaloneArgs r)) base pc := by
  by_cases small : physical len bytes control.length annex ≤ 4000000
  · obtain ⟨_, _, same, selected⟩ := h.measure ready ram input small
    by_cases good : annexOK annex = true
    · obtain ⟨_, _, saved, site⟩ := selected.select input same good
      exact (badControl site (input.leaf.keep saved) (fun ok => fail ⟨small, good, ok⟩)).keep saved
    cases annex with
    | none => exact (good rfl).elim
    | some data =>
      simp only [annexOK, Option.all_some, beq_iff_eq] at good
      exact badAnnex selected input same good
  exact oversize h ready ram input small

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
