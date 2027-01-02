import ExecTapRoute
import WalkExecAllSegmentInput
import WalkExecAllExtensionExit
import WalkExecAllExtensionWords
import ExecPolicySizeTail

/-! The packed reader has consumed the TAPBRANCH policy byte. Preserve both caller frames while the helper uses its own stack. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {b kind : UInt8} {work : Work} {calls : UInt32} {bs args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {v q r : Registers} {src id sel : UInt8} {p start word sha : Nat} {xs : Bytes}
open ExtensionOp

structure TapCaller (e : Main) (w t v : Registers) (b : UInt8) (m : RAM) : Prop where
  caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner
  frame : ExtensionOp.Frame e.domain t v (e.start+154) m
  machine : v 10 = e.v 10
  dst : v 12 = b.toNat%16
  reader : v 11 = e.v 2+10088

theorem TapCaller.keep (h : TapCaller e w t v b m)
    (spills : WalkSpills e.v a m)
    (same : ∀ i, ExtensionOp.base t+3800 ≤ i → i < t 2 → a i = m i) :
    TapCaller e w t v b a :=
  ⟨h.caller.keep spills, h.frame.keep (fun _ _ => rfl) same, h.machine, h.dst, h.reader⟩

theorem TapCaller.reject (h : TapCaller e w t v b m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (route : Tap.Route (loadLinked e.text 0) ext start)
    (code : Tap.Code (loadLinked e.text 0) start sites.byte sites.operand word sha writer)
    (frame : Tap.Frame e.domain v q (ext+435) m)
    (status : q 10 = 0) (hit : Link.AtPC e.text e.domain s fuel (start+203) q m)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m) :
    e.result none s := by
  have image := handler.move.image
  obtain ⟨_, saved, val, back⟩ := frame.finish code image hit
  exact handler.extensionReject layout h.caller (h.frame.keep saved (fun _ _ _ => rfl))
    (val.trans status) (back.then_tail image (by decide) (route.done _)) kept

theorem BaseHandler.tapEnter
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte)
    (route : Tap.Route (loadLinked e.text 0) ext start)
    (below : 0x1cbb0 ≤ e.v 2-execStackDepth)
    (dst : b.toNat%16 < 15)
    (h : ExtensionEntry e lengths storage k pos rest b st s a m work calls cursor
      (ext+131) w t u) :
    ∃ v n, TapCaller e w t v b m ∧ Tap.Stack e.domain v (ext+435) ∧
      Link.AtPC e.text e.domain s n start v m := by
  obtain ⟨n, hit⟩ := h.hit
  have image := handler.move.image
  have test := simple.tap rv u
  have ok := h.dest.trans h.dst
  dsimp only at test
  rw [if_neg (show ¬ put u 10 (rv.plus 0 14) 10 < u 9 by
    change ¬ 14 < u 9; omega)] at test
  have first := hit.then_tail image (by decide) test
  let y := put u 10 (rv.plus 0 14)
  have mode := simple.tapMode y
  rw [if_pos (show y 19 = 0 from h.execute)] at mode
  have setup := (first.then_tail image (by decide) mode).then_tail image (by decide)
    (route.setup rv y)
  let v := put (Tap.args rv y) 1 (address (ext+435))
  have call : Link.AtPC e.text e.domain s (n+2+1+3+2) start v m :=
    setup.then_tail image (by decide) (RV64.Replay.direct_call route.call _)
  have frame : ExtensionOp.Frame e.domain t v (e.start+154) m := by
    unfold v Tap.args y
    iterate 5 refine ExtensionOp.Frame.put ?_ _ _ (by decide)
    exact h.frame
  have := h.caller.inner.top.trans h.caller.args.sp
  have := frame.stack.top
  have := frame.stack.fits 2
  have := frame.sp
  have move (i j : Nat) (same : u i = t j) : rv.plus (u i) 0 = t j := by
    rw [same]; exact Nat.mod_eq_of_lt (frame.stack.fits j)
  refine ⟨v, _, ⟨h.caller, frame, (move 8 10 h.state).trans h.machine,
    (move 9 13 h.dest).trans h.dst, (move 18 11 h.rd).trans h.reader⟩,
    ⟨?_, rfl, by omega, ?_⟩, call⟩
  · exact PolicyOp.Size.AtWord.fits call frame.stack.fits (fun i outside =>
      frame.fixed i (by simp [volatile]; omega) (by omega) (by simp [ExtensionOp.slots]; omega))
  unfold Tap.base
  exact ⟨by omega, by omega, fun i lo hi => handler.segmentMapped i (by omega) (by omega)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
