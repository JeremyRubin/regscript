import Zstd.Build.Direct
import Zstd.Build.Default
import ZstdTableReuse

/-! The predefined LL table consumes no bytes after the mode byte.
    Reuse is unavailable on a fresh direct invocation. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM} {pc : Nat}

theorem DirectFirst.predefined (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (pc : Nat)
    (hit : Link.AtPC text domain s 240 ZstdPC.table t (Block.tableRAM u (frameRAM v a)))
    (mode : Block.modeByte u (frameRAM v a)/64 = 0) :
    ∃ table, Zstd.wireBuildFse 6 Zstd.Wire.llDefault = some table ∧
      DirectFseResult domain v m pc (some (table,Block.llInput u (frameRAM v a))) s := by
  have layout := ctx.layout
  obtain ⟨k,r,z,table,same,status,done,built⟩ :=
    Block.zstdFirstDefault hit ctx.input ctx.call.link ctx.first mode
      layout.space layout.rom layout.defaultAway layout.logOut layout.tableOut
  have rows := built.entries
  have depth := built.log
  rw [ctx.call.state,frameRAM.work h.toEntry a] at rows
  rw [ctx.call.state] at depth
  have := ctx.input.top
  have := layout.space.above
  have := layout.space.frame
  have hold (i : Nat) (lo : Block.sp u+192 ≤ i) (hi : i < Block.sp u+208) :
      z i = Block.tableRAM u (frameRAM v a) i :=
    built.keep i (.inr (by omega)) (.inl (by omega)) (.inl (by omega))
  obtain ⟨ptr,len⟩ := Block.tableRAM.input ctx.input ctx.present
  refine ⟨table,built.wire,w,u,t,a,240+k,r,z,ctx,same,status,done,rows,depth,?_,?_,?_⟩
  · rw [Block.llInput.size,← ctx.endPtr,Block.symbolLeft]
    refine (read_same 8 (Block.sp u+192) (fun i lo hi => hold i lo (by omega))).trans (ptr.trans ?_)
    have := ctx.present
    omega
  · rw [Block.llInput.size,Block.symbolLeft]
    exact (read_same 8 (Block.sp u+200) (fun i lo hi => hold i (by omega) hi)).trans len
  exact Block.FirstKept.ofCaller ctx.input layout.space fun i lo _ log away =>
    built.keep i (.inr lo) log (by omega)

theorem DirectFirst.repeatMode (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (hit : Link.AtPC text domain s 240 ZstdPC.table t (Block.tableRAM u (frameRAM v a)))
    (mode : Block.modeByte u (frameRAM v a)/64 = 3) :
    DirectFailure domain v pc s := by
  have bad := Block.directReuse h ctx.call ctx.input hit ctx.first mode
  exact ⟨240+105,Block.rejectedDirect h link ctx.args ctx.frame ctx.call bad⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
