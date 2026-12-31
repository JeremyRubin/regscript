import Zstd.Sequence.RestartSlots
import Zstd.Sequence.HistorySlots

/-! The entry sequence has the same live data as later iterations.
    Its remaining bit count is in register 31. The spill at stack+40
    need not contain that count until the first offset resolution. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {q : SequenceStart} {pc n tag : Nat} {f : RunForm} {data tail : List Byte}

theorem DirectHeaderResult.startLoop
    (res : DirectHeaderResult domain v m pc n (some (some q)) s)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (above : v 2 ≤ v 10) (plain : tag ≤ 1) (fits : n < f.capacity) :
    ∃ w u t a k b z spill, DirectFirst domain v m w u t a ∧
      Block.Region domain u (frameRAM v a) (v 10) ∧ q.Bounds ∧ q.input.size ≤ 131072 ∧
      Block.LoopRegs u b (v 10) (v 14-n) q ∧
      RestartSlots domain v u (frameRAM v a) z q (1,4,8) (literalSource v f) tag n 0 spill ∧
      Link.AtPC text domain s k (ZstdPC.block+958) b z := by
  obtain ⟨w,u,t,a,k,r,z,b,ctx,region,num,ready,input,ok,bounds,regs,hit⟩ := res
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.call.output
  have := h.innerTop
  have := h.top
  have := h.fits 2
  have keep (i : Nat) (lo : u 10+37 ≤ i) (work : i < v 10 ∨ v 10+5120 ≤ i) :
      Block.loopRAM u r z q i = frameRAM v a i := by
    rw [Block.loopRAM,Block.statesRAM.outside _ _ _ _ _ _ i (by omega) (by omega),
      Block.startRAM.outside _ _ _ i (by omega) (by omega) (by omega),
      ready.stable i (by omega) (by omega) (by omega) work]
    exact (Block.tableRAM.scratch _ _).outside ctx.input.space i (by omega)
  have desc : LoopOutput domain v u (Block.loopRAM u r z q) 0 := by
    refine ⟨by omega,fun i lo hi => h.mapped i (by omega) (by omega),?_,?_,?_,?_,?_⟩
    all_goals rw [ctx.call.output]
    · exact (read_same _ _ (fun i lo hi => keep i (by omega) (by omega))).trans ctx.dst
    · exact (read_same _ _ (fun i lo hi => keep i (by omega) (by omega))).trans ctx.pos
    · exact (read_same _ _ (fun i lo hi => keep i (by omega) (by omega))).trans
        (ctx.frame.size h.toDirectEntry)
    · exact (read_same _ _ (fun i lo hi => keep i (by omega) (by omega))).trans ctx.tape
    exact (read_same _ _ (fun i lo hi => keep i (by omega) (by omega))).trans ctx.callback
  have size : q.input.size ≤ 131072 := by rw [← ready.cursor.len]; exact input.size
  obtain ⟨ptr,kind,count⟩ := ready.literalFields (q := q) region
  obtain ⟨kindEq,ptrEq,_⟩ := ctx.payload h plain fits
  refine ⟨w,u,t,a,k,b,Block.loopRAM u r z q,_,ctx,region,bounds,size,regs,
    ⟨ctx.loopReturn h.toDirectEntry above ready.stable,desc,ready.initialSlots region ok bounds,
      (ready.historySlots ctx region ok bounds).history,rfl,ptr.trans ptrEq,kind.trans kindEq,
      count.trans num,?_,ready.loopROM region⟩,hit⟩
  have := region.data
  have := region.separate
  exact fun i hi => keep _ (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
