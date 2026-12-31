import Zstd.Sequence.StartTables
import Zstd.Sequence.Direct

/-! The backward stream must contain a marker and enough bits for
    the three initial states, even when all three logs are zero. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Block

def startStream (decoded : ThreeTables × ByteArray) : Option (ThreeTables × ByteArray × Nat) := do
  let (tables,tail) := decoded
  let left ← Zstd.startBits tail
  guard (tables.ll.log + tables.off.log + tables.ml.log ≤ left)
  return (tables,tail,left)

theorem TablesReady.stream {u r : Registers} {m z : RAM} {work : Nat}
    {tables : ThreeTables} {tail : ByteArray} {setup : TableSetup u m}
    (ready : TablesReady u m work r z tables tail setup) :
    startStream (tables,tail) =
      if startExit u z = 825 then some (tables,tail,startLeft u z) else none := by
  simp only [ready.startWire]
  unfold startStream
  dsimp only
  cases ok : Zstd.startBits tail with
  | none => simp
  | some left =>
    have val : startLeft u z = left := startLeft.wire tail ready.cursor.len (by
      intro j hj
      rw [startBase,ready.cursor.ptr,ready.cursor.bytes j hj]) ok
    rw [← val]
    simp [guard]
    split <;> rfl

end Block

variable {domain : Nat → Prop} {v w u t r : Registers} {m a z : RAM}
  {pc literals count : Nat} {s : Cpu}

theorem DirectFirst.startReturn (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (mem : ReturnBytes v u (frameRAM v a) z) :
    ReturnBytes v u (frameRAM v a) (Block.startRAM u r z) := by
  have := h.innerTop
  have := h.top
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.input.top
  constructor
  · intro i lo hi
    rw [Block.startRAM.outside u r z i (by omega) (by omega) (by omega), mem.spills i lo hi]
  intro i hi
  have inside := hi
  unfold live at inside
  rw [Block.startRAM.outside u r z i (by omega) (by omega) (by omega), mem.outer i hi]

def DirectStreamResult (domain : Nat → Prop) (v : Registers) (m : RAM) (pc literals count : Nat)
    (decoded : Option (Block.ThreeTables × ByteArray × Nat)) (s : Cpu) : Prop :=
  match decoded with
  | none => DirectFailure domain v pc s
  | some (tables,tail,left) => ∃ w u t a n r z b, DirectFirst domain v m w u t a ∧
      Block.Region domain u (frameRAM v a) (v 10) ∧
      Block.literalCount u (frameRAM v a) = literals ∧
      Block.sequenceCount u (frameRAM v a) = count ∧
      Block.TablesReady u (frameRAM v a) (v 10) r z tables tail ∧
      Block.StartInput domain u r z ∧ Block.startExit u z = 825 ∧
      Block.StartReady u r z b ∧ Block.startLeft u z = left ∧
      Link.AtPC text domain s n (ZstdPC.block+825) b (Block.startRAM u r z)

theorem DirectTablesResult.start {decoded : Option (Block.ThreeTables × ByteArray)}
    (res : DirectTablesResult domain v m pc literals count decoded s)
    (h : DirectEntry domain v) (link : v 1 = address pc) (above : v 2 ≤ v 10) :
    DirectStreamResult domain v m pc literals count (decoded.bind Block.startStream) s := by
  cases decoded with
  | none => exact res
  | some pair =>
    obtain ⟨tables,tail⟩ := pair
    obtain ⟨w,u,t,a,n,r,z,ctx,region,bound,lit,num,ready,hit⟩ := res
    have input := ready.startInput region bound
    obtain ⟨k,b,fixed,run,next⟩ := Block.startBits input hit
    rw [Option.bind_some,ready.stream]
    split
    · next ok =>
      rw [ok] at run
      exact ⟨w,u,t,a,n+k,r,z,b,ctx,region,lit,num,ready,input,ok,next ok,rfl,run⟩
    next bad =>
      have fail : Block.startExit u z = 502 := by
        unfold Block.startExit at bad ⊢
        split at bad
        · exact if_pos (by assumption)
        exact (bad rfl).elim
      rw [fail] at run
      exact ctx.unwind h link fixed (ctx.startReturn h (ctx.returnBytes h above ready.stable)) run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
