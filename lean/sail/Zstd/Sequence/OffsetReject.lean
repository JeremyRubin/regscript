import Zstd.Sequence.Header
import Zstd.Sequence.Lookup

/-! Stop on an offset symbol above the decoder's limit before the
    loop fetches another byte or writes any output. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {q : SequenceStart} {pc literals : Nat}

theorem DirectFirst.loopReturn (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (above : v 2 ≤ v 10)
    (stable : Block.Stable u (frameRAM v a) (v 10) z) :
    ReturnBytes v u (frameRAM v a) (Block.loopRAM u r z q) := by
  have := h.innerTop
  have := h.top
  have := ctx.call.sp
  have := ctx.input.top
  have saved := ctx.startReturn (r := r) h (ctx.returnBytes h above stable)
  constructor
  · intro i lo hi
    rw [Block.loopRAM,Block.statesRAM.outside _ _ _ _ _ _ i (by omega) (by omega)]
    exact saved.spills i lo hi
  intro i used
  have inside := used
  unfold live at inside
  rw [Block.loopRAM,Block.statesRAM.outside _ _ _ _ _ _ i (by omega) (by omega)]
  exact saved.outer i used

theorem DirectHeaderResult.rejectOffset {e : Zstd.Entry}
    (res : DirectHeaderResult domain v m pc literals (some (some q)) s)
    (h : DirectEntry domain v) (link : v 1 = address pc) (above : v 2 ≤ v 10)
    (entry : q.tables.off.entries[q.off]? = some e) (bad : 17 < e.symbol) :
    DirectFailure domain v pc s := by
  obtain ⟨w,u,t,a,n,r,z,b,ctx,region,_,ready,_,ok,bounds,regs,hit⟩ := res
  have slots := ready.initialSlots region ok bounds
  obtain ⟨row,d,eq,_,_,same,done⟩ := regs.offset region slots bounds hit
  obtain rfl := Option.some.inj (eq.symm.trans entry)
  rw [if_pos bad] at done
  have keep : Preserved b d := by
    intro i quiet
    simp [volatile] at quiet
    exact same i (by simp; omega)
  exact ctx.unwind h link (regs.toFixed.keep keep)
    (ctx.loopReturn h above ready.stable) done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
