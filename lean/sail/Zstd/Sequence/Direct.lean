import Zstd.Sequence.Enter
import Zstd.Sequence.Failure

/-! Lift all three table calls to the public direct decoder. Any failure
    returns through the real block and decoder epilogues. Success keeps
    the parsed tables and the exact remaining input for start_bits. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def DirectTablesResult (domain : Nat → Prop) (v : Registers) (m : RAM) (pc literals count : Nat)
    (decoded : Option (Block.ThreeTables × ByteArray)) (s : Cpu) : Prop :=
  match decoded with
  | none => DirectFailure domain v pc s
  | some (tables,rest) => ∃ w u t a n r z, DirectFirst domain v m w u t a ∧
      Block.Region domain u (frameRAM v a) (v 10) ∧ u 12 ≤ 131072 ∧
      Block.literalCount u (frameRAM v a) = literals ∧
      Block.sequenceCount u (frameRAM v a) = count ∧
      Block.TablesReady u (frameRAM v a) (v 10) r z tables rest ∧
      Link.AtPC text domain s n (ZstdPC.block+189) r z

private theorem DirectFirst.finishTables {domain : Nat → Prop} {v w u t : Registers}
    {m a : RAM} {pc literals count : Nat} {s : Cpu} {decoded : Option (Block.ThreeTables × ByteArray)}
    (ctx : DirectFirst domain v m w u t a) (h : DirectEntry domain v)
    (link : v 1 = address pc) (above : v 2 ≤ v 10)
    (region : Block.Region domain u (frameRAM v a) (v 10)) (bound : u 12 ≤ 131072)
    (lit : Block.literalCount u (frameRAM v a) = literals)
    (num : Block.sequenceCount u (frameRAM v a) = count)
    (res : Block.TablesResult domain u (frameRAM v a) (v 10) decoded s) :
    DirectTablesResult domain v m pc literals count decoded s := by
  cases decoded with
  | none => exact ctx.tableFailure h link above res
  | some pair =>
    obtain ⟨tables,rest⟩ := pair
    obtain ⟨fuel,r,z,hit,ready⟩ := res
    exact ⟨w,u,t,a,fuel,r,z,ctx,region,bound,lit,num,ready,hit⟩

open Classical in
theorem zstdThroughTables {parse : Table.Parser} (exec : Table.Executes parse)
    {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {pc n tag : Nat} {f : RunForm} {head : Byte} {tail data : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : TablesStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (many : head.toNat ≠ 0) :
    let body := f.header tag n ++ (data ++ head::tail)
    let decoded := if v 14 < body.length ∨ Block.badSequence (v 14-n) head tail then none
      else tail[Block.directExtra head]?.bind fun mode =>
        Block.readTables parse mode.toNat (Block.directTail head tail)
    Link.ThroughFills text domain (DirectTablesResult domain v m pc n
      (Block.directCount head tail) decoded) s := by
  refine zstdEnterSequences (Block.readTables parse) (DirectTablesResult domain v m pc n
    (Block.directCount head tail)) entry ram link h space.first plain fits payload many (fun _ failure => failure) ?_
  intro back w u t a ctx base bound lit num hit
  have region := ctx.region h.toDirectEntry space h.dataAbove base
  have fresh : readLE (frameRAM v a) 1 (u 10+36) = 0 := by
    rw [ctx.call.state]; exact Block.noPreviousTable _ _
  apply (region.plainTables exec fresh ctx.first ctx.present hit).map
  exact fun _ res => ctx.finishTables h.toDirectEntry link space.above region
    (Nat.le_trans bound h.small) lit num res

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
