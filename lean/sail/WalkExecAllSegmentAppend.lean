import ExecSegmentModel
import WalkExecAllSegmentState
import WalkExecAllSegmentSingle
import WalkExecAllSegmentPopState

/-! Either branch appends a suffix at the same cursor. Only plural
  selectors update the bank before the next iteration. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge SegmentOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}

theorem BaseHandler.segmentAppend
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : SegmentOp.Layout (loadLinked e.text 0) start)
    (plural : PluralCode (loadLinked e.text 0) start)
    (single : SingleCode (loadLinked e.text 0) start sites.source)
    (args : SegmentArgs e v)
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor parts)
    (live : Live e.domain v w pc m i parts.length) (tag : w 11 = sel.toNat)
    (hit : Link.AtPC e.text e.domain s fuel
      (if 128 ≤ sel.toNat ∧ sel.toNat < 192 then start+50 else start+110) w m) :
    SegmentResult e s v pc (start+38) i lengths storage k pos rest st a work calls cursor
      (SegmentOp.append st.registers k.ids.head? st.banks parts sel) := by
  have image := handler.move.image
  have scratch : e.v 2-writerDepth ≤ v 12 ∧ v 12+1024 ≤ e.v 2 :=
    ⟨args.lo, by have := args.hi; omega⟩
  unfold SegmentOp.append
  by_cases many : 128 ≤ sel.toNat ∧ sel.toNat < 192
  · rw [if_pos many] at hit ⊢
    have input := handler.pluralInput current.ready.cells args.machine args.above scratch
    cases head : st.banks with
    | nil =>
      rw [head] at input
      have step := plural.run image hit live tag many current.bound input
      obtain ⟨_, _, frame, stop⟩ := step
      exact current.failed (frame.abort layout image stop)
    | cons bank banks =>
      rw [head] at input
      have step := plural.run image hit live tag many current.bound input
      dsimp only at step ⊢
      split
      · rename_i ok
        rw [if_pos ok] at step
        obtain ⟨_, _, _, next, writes, count, desc, back⟩ := step
        have ready := current.ready.segmentPop handler head ok.1 scratch ok.2 writes count
        have size : (bank.values.drop (bank.values.length-(sel.toNat-127))).length =
            sel.toNat-127 := by rw [List.length_drop]; omega
        refine ⟨_, _, _, current.extend args ready (by rw [size]; exact ok.2)
          (by rw [size]; exact writes) desc, ?_, back⟩
        rw [List.length_append, size]
        exact next
      · rename_i no
        rw [if_neg no] at step
        obtain ⟨_, _, frame, stop⟩ := step
        exact current.failed (frame.abort layout image stop)
  rw [if_neg many] at hit ⊢
  have step := handler.segmentSingle single layout current.ready hit live tag current.bound
    args.machine args.above scratch
  by_cases space : parts.length < 64
  · rw [if_pos space] at step ⊢
    cases found : SourceOp.value st.registers st.banks k.ids.head? sel with
    | none =>
      rw [found] at step
      exact current.failed step
    | some xs =>
      rw [found] at step
      obtain ⟨_, _, z, next, same, desc, back⟩ := step
      have ready := current.ready.scratch (z := z) handler.ctrl.entry handler.space
        handler.arena handler.origin (fun j outside => same j (by omega))
      refine ⟨_, _, _, current.extend args ready (by simp; omega)
        (fun j away _ => same j away) desc, ?_, back⟩
      rw [List.length_append]
      exact next
  rw [if_neg space] at step ⊢
  exact current.failed step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
