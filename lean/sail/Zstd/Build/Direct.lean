import Zstd.Sequence.Count
import Zstd.Build.DirectStorage
import ZstdSequenceDirect

/-! Reach the first table from the public decoder using the declared
    length, literal header, sequence count and mode byte on the wire. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure DirectFirst (domain : Nat → Prop) (v : Registers) (m : RAM)
    (w u t : Registers) (a : RAM) : Prop where
  args : Arguments v w ZstdPC.raw
  frame : ReturnFrame v w m (frameRAM v a)
  call : BlockCall v w u a ZstdPC.decode
  input : Block.Input domain u
  layout : Block.FirstLayout domain u (frameRAM v a)
  first : Block.FirstTable u (frameRAM v a) t ZstdPC.block
  endPtr : u 11 + u 12 = v 11 + v 12
  present : Block.modeIndex u (frameRAM v a) < u 12
  dst : readLE (frameRAM v a) 8 (stack v+8) = v 13
  pos : readLE (frameRAM v a) 4 (stack v+16) = 0
  tape : readLE (frameRAM v a) 8 (stack v+24) = 0
  callback : readLE (frameRAM v a) 8 (stack v+168) = 0
  body : u 11 = v 11+(sizeField (v 14)).length
  source : ∀ i, i < u 12 → frameRAM v a (u 11 + i) = m (u 11 + i)

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {pc n tag : Nat} {f : RunForm} {head mode : Byte} {tail data : List Byte}

theorem zstdToFirst (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : DirectStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (many : head.toNat ≠ 0)
    (present : tail[Block.directExtra head]? = some mode)
    (admitted : (f.header tag n ++ (data ++ head::tail)).length ≤ v 14)
    (valid : ¬Block.badSequence (v 14-n) head tail) :
    Link.ThroughFills text domain (fun back =>
      ∃ w u t a, DirectFirst domain v m w u t a ∧
        Block.modeByte u (frameRAM v a) = mode.toNat ∧
        Block.llInput u (frameRAM v a) = Block.directTail head tail ∧
        v 11 ≤ u 11 ∧ u 12 ≤ v 14 ∧
        Block.literalCount u (frameRAM v a) = n ∧
        Block.sequenceCount u (frameRAM v a) = Block.directCount head tail ∧
        Link.AtPC text domain back 240 ZstdPC.table t (Block.tableRAM u (frameRAM v a))) s := by
  let body := f.header tag n ++ (data ++ head::tail)
  have prefixEq : prefixResult (v 11) (sizeField (v 14) ++ body) = v 14 := by
    have := h.space
    have := h.dataAbove
    have size : body.length ≤ v 14 := admitted
    rw [(sizeField.shape h.small).result h.small (by omega) (by simp [body]; omega), if_pos size]
  apply (zstdToBlock entry ram h.toDirectEntry h.source prefixEq).map
  rintro back ⟨w,u,args,frame,call,hit⟩
  have size := Nat.le_trans admitted h.small
  have layout := h.layout w size
  have source := space.first h size call
  obtain ⟨input,bytes⟩ := Block.LiteralInput.fromCall h layout frame call hit
  obtain ⟨raw,count,room,nonempty,index,byte,suffix,checks⟩ :=
    Block.directInput plain fits payload bytes (call.len.trans layout.len) many present
  obtain ⟨live,enough,reserved⟩ := checks (by rw [call.limit]; exact valid)
  have limit : n ≤ u 14 := by
    rw [Block.matchRoom,count] at enough
    omega
  have run := Block.zstdBlockSequenceHeader hit input call.link raw (by rw [count]; exact limit)
    (by rw [call.limit]; exact h.small) room nonempty
    (fun i lo hi => source.space.header i lo (by omega)) source.space.frame
  rw [if_neg (by omega)] at run
  obtain ⟨t,first,ready⟩ := run
  refine ⟨w,u,t,_,⟨args,frame,call,input,source,first,?_,index,layout.dst,layout.pos,layout.tape,
    layout.callback,call.data.trans layout.ptr,?_⟩,
    byte,suffix,?_,?_,count,?_,ready⟩
  · simp only [call.data,layout.ptr,call.len,layout.len,h.source.length,List.length_append,Nat.add_assoc]
  · intro i hi
    have bound : i < body.length := by rw [call.len,layout.len] at hi; exact hi
    have mem := List.getElem?_eq_getElem bound
    have orig := h.source.bytes ((sizeField (v 14)).length + i) body[i] (by
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact mem)
    apply UInt8.toNat_inj.mp
    refine (bytes i body[i] mem).trans ?_
    rw [call.data,layout.ptr,Nat.add_assoc]
    exact orig.symm
  · rw [call.data,layout.ptr]; omega
  · rw [call.len,layout.len]; exact admitted
  exact Block.directCountAt plain fits payload bytes (call.len.trans layout.len) many present

def DirectFailure (domain : Nat → Prop) (v : Registers) (pc : Nat) (back : Cpu) :=
  ∃ fuel r z, Preserved v r ∧ r 10 = 0 ∧ Link.AtPC text domain back fuel pc r z

/-- A failed FSE read may have published a log. That slot does not
    overlap any live byte of the two enclosing decoder frames. -/
theorem DirectFirst.reject (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (bad : Block.FirstReturn domain u t (frameRAM v a) (ZstdPC.decode+119) none s) :
    DirectFailure domain v pc s := by
  obtain ⟨n,z,⟨r,same,status,back⟩,_,_,stable⟩ := bad
  have := h.innerTop
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.input.top
  have hold (i : Nat) (used : live v i) : z i = frameRAM v a i := by
    unfold live at used
    exact (stable i (by omega) (.inr (by omega))).trans
      ((Block.tableRAM.scratch u (frameRAM v a)).outside ctx.input.space i (.inr (by omega)))
  obtain ⟨out,kept,result,done⟩ := zstdAfterBlock h link ctx.args ctx.frame ctx.call same hold back
  rw [blockResult,if_pos status] at result
  exact ⟨_,out,z,kept,result,done⟩

def DirectFseResult (domain : Nat → Prop) (v : Registers) (m : RAM) (pc : Nat)
    (decoded : Option (Zstd.Table × ByteArray)) (back : Cpu) : Prop :=
  match decoded with
  | none => DirectFailure domain v pc back
  | some (table,rest) => ∃ w u t a k r z,
      DirectFirst domain v m w u t a ∧ Preserved t r ∧ r 10 = 1 ∧
      Link.AtPC text domain back k (ZstdPC.block+166) r z ∧
      Build.TableAt (v 10) z table ∧ readLE z 4 (inner v+108) = table.log ∧
      readLE z 8 (Block.sp u+192) = v 11+v 12-rest.size ∧
      readLE z 8 (Block.sp u+200) = rest.size ∧
      Block.FirstKept u (frameRAM v a) z

theorem DirectFirst.finish {decoded : Option (Zstd.Table × ByteArray)}
    (ctx : DirectFirst domain v m w u t a) (h : DirectEntry domain v) (link : v 1 = address pc)
    (reply : Block.FirstReturn domain u t (frameRAM v a) (ZstdPC.decode+119) decoded s) :
    DirectFseResult domain v m pc decoded s := by
  cases decoded with
  | none => exact ctx.reject h link reply
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    obtain ⟨k,r,z,left,same,status,done,rows,depth,smaller,next,len,tail,keep⟩ := reply
    have size : rest.size = left := by
      rw [tail,ByteArray.size_extract,Block.llInput.size]
      omega
    rw [ctx.call.state,frameRAM.work h.toEntry a] at rows
    rw [ctx.call.state] at depth
    rw [ctx.endPtr,← size] at next
    exact ⟨w,u,t,a,k,r,z,ctx,same,status,done,rows,depth,next,len.trans size.symm,keep⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
