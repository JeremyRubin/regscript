import Zstd.Sequence.Site
import ZstdTableReader

/-! Mode two inherits the caller's link. Its two bounds and its log
    address depend on the alphabet selected by sequence_table. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {w t : Registers} {m : RAM} {input : ByteArray}
  {s : Cpu} {pc fuel : Nat}

theorem ReaderCall.source (call : ReaderCall w t) (m : RAM) :
    Fse.src t m = Table.source w m := by rw [Fse.src,call.input]; rfl

theorem Site.reader (site : Site domain w m input) (link : w 1 = address pc)
    (mode : w 14 = 2) (hit : Link.AtPC text domain s fuel ZstdPC.table w m) :
    ∃ t, ReaderCall w t ∧ Link.AtPC text domain s (fuel+20) ZstdPC.readFse t m ∧
      t 1 = address pc ∧ Fse.ReaderInput domain t m ∧ Fse.Storage domain t m ∧
      Fse.src t m ≠ 0 ∧ Fse.size t m = input.size := by
  have := site.index
  have := site.frame
  have := site.above
  have := site.room
  have := site.work
  have := site.dest
  have := site.data
  obtain ⟨t,call,entry⟩ := zstdReadFse hit mode site.index site.rom (by unfold logAddress; omega)
  have stack : t 2 = w 2 := call.kept 2 rfl
  have ptr := call.source m
  have len : Fse.size t m = input.size := by rw [Fse.size,call.input,site.len]
  have cap : 4 * 2^t 13 = capacity (w 13) := by rw [call.max]; rfl
  have cur := call.input
  have dst := call.table
  have out := call.log
  unfold logAddress at out
  refine ⟨t,call,entry,(call.kept 1 rfl).trans link,?_,?_,by omega,len⟩
  · refine ⟨⟨?_,by omega,?_,by rw [cur]; exact site.cursor,by omega,by omega⟩,
      ?_,by rw [call.size]; exact (params _).1,by omega,?_,?_,.inl (by omega)⟩
    · intro i
      by_cases physical : 0 < i ∧ i < 32
      · obtain ⟨_,_,ready,_⟩ := entry
        obtain ⟨word,val,_⟩ := ready.gprs ⟨i-1,by omega⟩
        change word.toNat = t (i-1+1) at val
        rw [Nat.sub_add_cancel physical.1] at val
        rw [← val]; exact word.isLt
      rw [call.kept i (by simp [volatile]; omega)]
      exact site.regs i
    · unfold Fse.sp
      exact fun i lo hi => site.stack i (by omega) (by omega)
    · rw [call.max,maxLog]; split <;> decide
    · rw [len,ptr]; exact site.fits
    rw [len,ptr]; exact site.mapped
  refine ⟨⟨by omega,?_,by omega,?_,by omega,by omega,by omega⟩,
    ?_,by omega,by omega,?_,by omega,by omega,by omega⟩
  · exact fun i lo hi => site.stack i (by omega) (by omega)
  · rw [cap,dst]; exact site.table
  · exact fun i lo hi => site.header i (by omega) (by omega)
  rw [cap,dst,ptr,len]; exact site.separate

theorem Site.afterReader {decoded : Option (Zstd.Table × ByteArray)}
    (site : Site domain w m input) (call : ReaderCall w t)
    (reply : Fse.ReaderReturn domain t m pc input decoded s) :
    Result domain w m pc input decoded s := by
  have stack := call.kept 2 rfl
  unfold Fse.ReaderReturn at reply
  cases decoded with
  | none =>
    obtain ⟨n,z,⟨r,same,status,back⟩,_,keep⟩ := reply
    rw [stack,call.log] at keep
    exact ⟨n,r,z,call.kept.trans same,back,fun i lo _ log _ => keep i lo log,status⟩
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    obtain ⟨left,tail,n,z,⟨r,same,status,back⟩,rows,depth,limit,short,next,len,_,keep⟩ := reply
    have size : Fse.size t m = input.size := by rw [Fse.size,call.input,site.len]
    rw [size] at short
    have count : rest.size = left := by rw [tail,ByteArray.size_extract]; omega
    rw [stack,call.input,call.log,call.table,call.max] at keep
    rw [call.table] at rows
    rw [call.log] at depth
    rw [call.max] at limit
    rw [call.input,call.source,size] at next
    rw [call.input] at len
    refine ⟨n,r,z,call.kept.trans same,back,keep,status,rows,depth,limit,by omega,?_,?_,?_⟩
    · rw [count]; exact tail
    · rw [count]; exact next
    rw [count]; exact len

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
