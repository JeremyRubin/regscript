import Zstd.Sequence.Initial
import Zstd.Sequence.Stream

/-! A nonzero count byte cannot select the literal-only return.
    Successful sequence headers resume at the first sequence with
    the exact reference tables, indices, input and remaining bits. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def DirectHeaderResult (domain : Nat → Prop) (v : Registers) (m : RAM) (pc literals : Nat)
    (decoded : Option (Option SequenceStart)) (s : Cpu) : Prop :=
  match decoded with
  | none => DirectFailure domain v pc s
  | some none => False
  | some (some q) => ∃ w u t a n r z b, DirectFirst domain v m w u t a ∧
      Block.Region domain u (frameRAM v a) (v 10) ∧
      Block.literalCount u (frameRAM v a) = literals ∧
      Block.TablesReady u (frameRAM v a) (v 10) r z q.tables q.input ∧
      Block.StartInput domain u r z ∧ Block.startExit u z = 825 ∧ q.Bounds ∧
      Block.LoopRegs u b (v 10) (v 14-literals) q ∧
      Link.AtPC text domain s n (ZstdPC.block+958) b (Block.loopRAM u r z q)

theorem DirectStreamResult.initial {domain : Nat → Prop} {v : Registers} {m : RAM}
    {pc literals count : Nat} {s : Cpu} {decoded : Option (Block.ThreeTables × ByteArray × Nat)}
    (res : DirectStreamResult domain v m pc literals count decoded s) :
    DirectHeaderResult domain v m pc literals ((decoded.map (Block.firstStates count)).map some) s := by
  cases decoded with
  | none => exact res
  | some pair =>
    obtain ⟨tables,tail,left⟩ := pair
    obtain ⟨w,u,t,a,n,r,z,b,ctx,region,lit,num,ready,input,ok,load,rfl,hit⟩ := res
    obtain ⟨k,p,regs,run⟩ := ready.initial input ok load num hit
    change Block.LoopRegs u p (v 10) (Block.matchRoom u (frameRAM v a)) _ at regs
    rw [Block.matchRoom,ctx.call.limit,lit] at regs
    exact ⟨w,u,t,a,n+k,r,z,p,ctx,region,lit,ready,input,ok,
      Block.firstStates.bounds count tables tail (u := u) (z := z) ready.cursor.len ok,regs,run⟩

def Block.readInitial (parse : Table.Parser) (mode : Nat) (tail : ByteArray) (count : Nat) :=
  ((Block.readTables parse mode tail).bind Block.startStream).map (Block.firstStates count)

open Classical in
theorem zstdThroughHeader {parse : Table.Parser} (exec : Table.Executes parse)
    {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {pc n tag : Nat} {f : RunForm} {head : Byte} {tail data : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : TablesStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (many : head.toNat ≠ 0) :
    let body := f.header tag n ++ (data ++ head::tail)
    let decoded := if v 14 < body.length ∨ Block.badSequence (v 14-n) head tail then none
      else tail[Block.directExtra head]?.bind fun mode =>
        (Block.readInitial parse mode.toNat (Block.directTail head tail)
          (Block.directCount head tail)).map some
    Link.ThroughFills text domain (DirectHeaderResult domain v m pc n decoded) s := by
  have run := zstdThroughTables exec entry ram link h space plain fits payload many
  intro body
  dsimp only at run ⊢
  split
  · next bad =>
    rw [if_pos bad] at run
    exact run
  next good =>
    rw [if_neg good] at run
    cases mode : tail[Block.directExtra head]? with
    | none => rw [mode] at run; exact run
    | some b =>
      rw [mode,Option.bind_some] at run
      rw [Option.bind_some]
      exact run.map fun _ result => (result.start h.toDirectEntry link space.above).initial

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
