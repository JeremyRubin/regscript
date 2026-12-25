import WalkExecAllSegmentLoop
import WalkExecAllSegmentStart
import WalkExecAllSegmentExit

/-! The two independent fees surround the selector traversal.
  Zero selectors return without entering the loop or changing the meter. -/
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

theorem BaseHandler.segmentDecode {b : UInt8}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (abi : BaseArgs e.v t e.start b) (args : SegmentCall e v t)
    (size : v 14 = tags.length)
    (current : SegmentState e v lengths storage k pos (tags++rest) st m a work calls cursor [])
    (frame : SegmentOp.Frame e.domain v (put v 2 (SegmentOp.base v)) pc m)
    (hit : Link.AtPC e.text e.domain s fuel (start+14) (put v 2 (SegmentOp.base v)) m)
    (lo : e.v 2-writerDepth ≤ SegmentOp.base v) :
    SegmentReturn e s v pc lengths storage k (pos+tags.length) rest a calls cursor
      (SegmentOp.decode k.ids.head? tags st) := by
  have entered := handler.segmentStart code.layout code.charge abi args current frame hit lo
  rw [size] at entered
  unfold SegmentOp.decode
  by_cases bound : tags.length ≤ 64
  · rw [if_pos bound]
    by_cases paid : VM.units tags.length ≤ st.remaining
    · rw [if_pos paid]
      rw [if_neg (show ¬ (64 < tags.length ∨ st.remaining < VM.units tags.length)
        by omega)] at entered
      by_cases empty : tags.length = 0
      · rw [if_pos empty] at entered
        have nil := List.length_eq_zero_iff.mp empty
        subst tags
        simpa [collect, VM.units] using entered
      rw [if_neg empty] at entered
      obtain ⟨z, w, n, charged, live, loop⟩ := entered
      have endLoop := handler.segmentLoop code args.toSegmentArgs (by omega)
        (by omega) (fun eq => empty (by rw [eq]; rfl)) charged live loop
      change SegmentResult _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (collect st.registers k.ids.head? tags [] st.banks) at endLoop
      cases outcome : collect st.registers k.ids.head? tags [] st.banks with
      | none =>
        rw [outcome] at endLoop
        exact endLoop
      | some pair =>
        obtain ⟨parts, banks⟩ := pair
        rw [outcome] at endLoop
        obtain ⟨_, _, _, result, next, done⟩ := endLoop
        exact handler.segmentExit code.layout code.charge abi args result next done
    rw [if_neg paid]
    rw [if_pos (Or.inr (Nat.lt_of_not_ge paid))] at entered
    exact entered
  rw [if_neg bound]
  rw [if_pos (Or.inl (Nat.lt_of_not_ge bound))] at entered
  exact entered

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
