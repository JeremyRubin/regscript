import Zstd.Build.DirectInput
import Zstd.Build.DirectStorage
import Zstd.Build.Default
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
  args : Arguments v w 6551
  frame : ReturnFrame v w m (frameRAM v a)
  call : BlockCall v w u a 6589
  input : Block.Input domain u
  layout : Block.FirstLayout domain u (frameRAM v a)
  first : Block.FirstTable u (frameRAM v a) t 6833
  endPtr : u 11 + u 12 = v 11 + v 12
  present : Block.modeIndex u (frameRAM v a) < u 12

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {pc n tag : Nat} {f : RunForm} {head mode : Byte} {tail data : List Byte}

theorem zstdToFirst (entry : Ready s v (ptr 6551)) (ram : Covers s m domain)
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
        Link.AtPC text domain back 240 8697 t (Block.tableRAM u (frameRAM v a))) s := by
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
  refine ⟨w,u,t,_,⟨args,frame,call,input,source,first,?_,index⟩,byte,suffix,ready⟩
  simp only [call.data,layout.ptr,call.len,layout.len,h.source.length,List.length_append,Nat.add_assoc]

def DirectFailure (domain : Nat → Prop) (v : Registers) (pc : Nat) (back : Cpu) :=
  ∃ fuel r z, Preserved v r ∧ r 10 = 0 ∧ Link.AtPC text domain back fuel pc r z

/-- A failed FSE read may have published a log. That slot does not
    overlap any live byte of the two enclosing decoder frames. -/
theorem DirectFirst.reject (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (bad : Block.FirstReturn domain u t (frameRAM v a) 6708 none s) :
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
      Link.AtPC text domain back k (6833+166) r z ∧
      Build.TableAt (v 10) z table ∧ readLE z 4 (inner v+108) = table.log ∧
      readLE z 8 (Block.sp u+192) = v 11+v 12-rest.size ∧
      readLE z 8 (Block.sp u+200) = rest.size ∧
      Block.FirstKept u (frameRAM v a) z

theorem DirectFirst.finish {decoded : Option (Zstd.Table × ByteArray)}
    (ctx : DirectFirst domain v m w u t a) (h : DirectEntry domain v) (link : v 1 = address pc)
    (reply : Block.FirstReturn domain u t (frameRAM v a) 6708 decoded s) :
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

/-- A fresh direct invocation with predefined literal lengths reaches
    the next table with the 64 rows in the caller's original workspace. -/
theorem zstdDirectDefault (entry : Ready s v (ptr 6551)) (ram : Covers s m domain)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : DirectStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (many : head.toNat ≠ 0)
    (present : tail[Block.directExtra head]? = some mode)
    (admitted : (f.header tag n ++ (data ++ head::tail)).length ≤ v 14)
    (valid : ¬Block.badSequence (v 14-n) head tail) (predefined : mode.toNat/64 = 0) :
    Link.ThroughFills text domain (fun back =>
      ∃ w u t a k r z table, DirectFirst domain v m w u t a ∧
        Preserved t r ∧ r 10 = 1 ∧ Link.AtPC text domain back k (6833+166) r z ∧
        Block.FirstDefault u (frameRAM v a) z table ∧ Build.TableAt (v 10) z table) s := by
  apply (zstdToFirst entry ram h space plain fits payload many present admitted valid).map
  rintro back ⟨w,u,t,a,ctx,byte,_,hit⟩
  have layout := ctx.layout
  obtain ⟨k,r,z,table,same,status,done,built⟩ :=
    Block.zstdFirstDefault hit ctx.input ctx.call.link ctx.first (by rw [byte,predefined])
      layout.space layout.rom layout.defaultAway layout.logOut layout.tableOut
  have rows := built.entries
  rw [ctx.call.state,frameRAM.work h.toEntry a] at rows
  exact ⟨w,u,t,a,240+k,r,z,table,ctx,same,status,done,built,rows⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
