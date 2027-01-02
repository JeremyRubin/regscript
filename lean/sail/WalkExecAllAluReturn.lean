import WalkAluExecution
import WalkAluSelect
import WalkAluStatus
import WalkExecAllAluCall

/-! Restore the nested ALU frame after a successful or rejected policy operation. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

open ReleaseBatch CSource.Charge
variable {e : Main} {t caller : Registers} {z : RAM} {owner d off reader policy : Nat}

theorem aluStatus (args : TableArgs domain v w) (call : ExecCall v w off owner)
    (frame : DequeFrame domain v w caller pc m)
    (ok : Status text domain s w (off+216) m d) :
    AtStatus text domain s v caller pc m off owner d := by
  obtain ⟨_, _, same, value, out⟩ := ok
  have held : Restores w _ := fun i _ quiet => same i quiet
  exact ⟨_, _, out, args.restored held out, frame.steady (.ofRestores held),
    call.toExecRegs.after held, value⟩

private theorem resume {ok : Bool} (r : Grouped.Reader text start site byte)
    (h : Caller domain w (off+216) p len)
    (args : TableArgs domain v w) (call : ExecCall v w off owner)
    (frame : DequeFrame domain v w caller pc a) (link : u 1 = address (start+240))
    (n : Nested Grouped.layout domain w (off+216) u m t a)
    (answer : PolicyOp.Answer text domain s t (site+78) z ok)
    (saved : WalkSpills v z a) (local_ : ∀ i, t 2+40 ≤ i → i < v 2 → z i = a i) :
    AtStatus text domain s v caller pc z off owner (stepStatus ok.toNat) := by
  let outer : WalkCaller domain v w u caller pc a off owner :=
    ⟨args, call, frame, n.outer⟩
  have kept := outer.keep saved
  obtain ⟨_, q, regs, value, out⟩ := answer
  have next : Nested Grouped.layout domain w (off+216) u z t z := by
    refine ⟨kept.inner, fun _ _ _ => rfl, n.sp, n.fixed, ?_⟩
    intro x mem
    have bounds := Grouped.layout.bounds x mem
    have lo : 40 ≤ x.2 := bounds.1
    have hi : x.2 + 8 ≤ 80 := bounds.2
    have top : Grouped.layout.bottom w + 80 = base w := Grouped.layout.top h
    have := h.top
    have := n.sp
    have := args.sp
    exact (read_same _ _ (fun i low high => local_ i (by omega) (by omega))).trans (n.saved x mem)
  rw [← value]
  exact aluStatus args call kept.outer (r.finish h out (next.resume regs) link)

theorem aluCall {kind l r : UInt8} {f : Registers}
    (reader : Grouped.Reader e.text e.start site byte)
    (h : Caller e.domain w (e.site+216) p len)
    (args : TableArgs e.domain e.v w) (call : ExecCall e.v w e.site e.owner)
    (frame : DequeFrame e.domain e.v w e.caller e.pc a) (link : u 1 = address (e.start+240))
    (n : Nested Grouped.layout e.domain w (e.site+216) u m t a)
    (input : Grouped.PolicyInput e.domain f t site a l r kind)
    (machine : f 9 = w 10) (dst : f 8 = b.toNat%16)
    (hit : Link.AtPC e.text e.domain s fuel policy t a) :
    AluCall e s b kind l r policy (site+78) t a := by
  have top : Grouped.layout.bottom w + 80 = base w := Grouped.layout.top h
  have := h.top
  have := n.sp
  have := args.sp
  refine ⟨by omega, input.stack.fits, input.stack.link, input.machine.trans (machine.trans call.machine),
    ?_, input.kindEq, input.dest.trans dst, input.input, ⟨_, hit⟩, ?_⟩
  · rw [input.reader, input.sp]
  exact fun answer spills low => resume reader h args call frame link n answer spills low

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
