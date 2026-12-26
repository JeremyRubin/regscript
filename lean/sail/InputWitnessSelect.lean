import InputWitnessLoop
import InputWitnessAnnex

/-! After the loop the verifier selects the declared program, control
  and annex arguments. A bad annex returns before control admission. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w t r : Registers}
  {base callback stream len wire bytes c n p k fuel total : Nat}
variable {annex : Option (List UInt8)}

structure AtControl (domain : Nat → Prop) (s : Cpu) (base : Nat) (r w : Registers)
    (callback total wire bytes c n p k : Nat) (m : RAM) : Prop where
  hit : ∃ fuel, Link.AtPC text domain s fuel (inputBase+105) w m
  frame : PooledStack domain base r m
  fixed : Fixed base (args r) w
  workspace : w 10 = r 10
  verifier : w 11 = r 11
  items : w 12 = r 12
  pool : w 15 = r 15
  output : w 16 = Verifier.Pooled.frame r+4
  auth : w 28 = callback
  sum : w 29 = total
  program : readLE m 8 (base+432) = wire
  length : readLE m 8 (base+440) = bytes
  control : w 5 = c
  size : w 14 = n
  annex : w 7 = p
  annexLen : w 6 = k

def annexOK (annex : Option (List UInt8)) :=
  annex.all (fun data => data.head? == some 0x50)

theorem AtSelection.select (h : AtSelection domain s base r w callback total m)
    (program : WitnessItem domain m (r 12+16) wire bytes)
    (control : WitnessItem domain m (r 12+32) c n)
    (extra : AnnexItem domain m r p annex)
    (apart : r 12 + 16 * r 13 ≤ base ∨ base+464 ≤ r 12)
    (payload : AuthSpan domain base p (annex.getD []).length (annex.getD []) m) :
    if annexOK annex then ∃ t a, FrameWrites base a m ∧
      AtControl domain s base r t callback total wire bytes c n p (annex.getD []).length a
    else Rejected domain s r := by
  obtain ⟨_, pos⟩ := h.hit
  have items : w 12 = r 12 := h.live.items
  have count : w 13 = r 13 := h.live.count
  have second : WitnessItem domain m (w 12+16) wire bytes := by rw [items]; exact program
  have third : WitnessItem domain m (w 12+32) c n := by rw [items]; exact control
  have read := select_code.fetch verifier_image pos h.frame.input h.fixed second third
  have same : FrameWrites base (spanRAM m base wire bytes) m := spanRAM.keep
  have frame := h.frame.keep (a := spanRAM m base wire bytes)
    (fun k lo _ => spanRAM.same (by omega)) (h.frame.retain fun k away => same k (by omega))
  have live := h.fixed.spans rv wire bytes c n
  obtain ⟨pointer, length⟩ := spanRAM.words second base
  cases annex with
  | none =>
    have count3 : r 13 = 3 := extra.1
    have null : p = 0 := extra.2
    rw [if_pos (by omega)] at read
    have done := read.then_tail verifier_image (by decide) (select_code.absent rv _)
    have fixed := (live.write 7 0 (by decide)).write 6 0 (by decide)
    rw [if_pos (by decide : annexOK none = true)]
    exact ⟨_, _, same, ⟨_, done⟩, frame, fixed, h.live.workspace, h.live.verifier,
      items, h.live.pool, h.live.output, h.live.auth, h.sum, pointer, length,
      rfl, rfl, null.symm, rfl⟩
  | some data =>
    have count4 : r 13 = 4 := extra.1
    rw [if_neg (by omega)] at read
    let t := spans rv w wire bytes c n
    have last : WitnessItem domain (spanRAM m base wire bytes) (t 12+48) p data.length := by
      have : t 12 = r 12 := items
      rw [this]
      exact extra.2.keep fun i lo hi => same i (by omega)
    have next := select_code.annex verifier_image read live last (payload.keep same)
    simp only [annexOK, Option.all_some, beq_iff_eq]
    split at next
    · rename_i tag
      rw [if_pos tag]
      have held := (live.write 6 data.length (by decide)).tagged p 0x50
      exact ⟨_, _, same, ⟨_, next⟩, frame, held, h.live.workspace, h.live.verifier,
        items, h.live.pool, h.live.output, h.live.auth, h.sum, pointer, length,
        rfl, rfl, rfl, rfl⟩
    rename_i tag
    rw [if_neg tag]
    obtain ⟨_, _, step, held⟩ := next
    exact frame.reject step held

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
