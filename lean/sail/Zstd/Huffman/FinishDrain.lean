import Zstd.Huffman.FinishSite

/-! Both terminal emit paths share this call. A failing emit may
    leave partially written output. A successful emit preserves the
    existing output and writes exactly the bytes of the final drain. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)
open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r b : Registers} {m a z A : RAM}
  {body : List Byte} {tree : Zstd.Huffman} {ss : List Segment}
  {fuel pc pos n idx width : Nat} {out : Array UInt8}

private theorem written {more : ByteArray} (ctx : LoopFrame domain v m w u a)
    (h : LiteralEntry domain v m body)
    (bytes : ∀ i, i < out.size → out[i]? = some (z (v 13 + i)))
    (call : Block.FinalCall u t n)
    (stable : Emit.CodedStable t z A (v 13) out.size)
    (append : Emit.Appended .empty more A (v 13+out.size) n) :
    (out ++ more.data).size = out.size+n ∧
    ∀ i, i < (out ++ more.data).size → (out ++ more.data)[i]? = some (A (v 13 + i)) := by
  have := ctx.call.sp
  have := ctx.call.output
  have := ctx.call.state
  have := ctx.input.top
  have := h.top
  have := h.innerTop
  have := h.outputAbove
  have := call.stack
  have := call.output
  have := call.literals
  have := call.count
  have len : more.data.size = n := by
    have eq := append.size
    rw [ByteArray.size_empty,Nat.zero_add] at eq
    exact eq
  rw [Array.size_append,len]
  refine ⟨rfl,?_⟩
  intro i inside
  by_cases earlier : i < out.size
  · rw [Array.getElem?_append_left earlier,
      stable.outside _ (by omega) (by omega) (by omega) (by omega)]
    exact bytes i earlier
  rw [Array.getElem?_append_right (by omega),show v 13 + i = v 13+out.size+(i-out.size) by omega]
  have got := append.bytes (i-out.size) (by omega)
  rw [ByteArray.size_empty,Nat.zero_add,getElem?_pos more _ (by change _ < more.data.size; omega)]
    at got
  rw [getElem?_pos _ _ (by omega)]
  exact got

theorem LoopFrame.drainCoded (ctx : LoopFrame domain v m w u a) (run : Emit.Runs)
    (h : LiteralEntry domain v m body) (link : v 1 = address pc)
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (apart : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (fit : out.size+remaining ss ≤ v 14)
    (saved : ReturnBytes v u (frameRAM v a) z)
    (output : LoopOutput domain v u z out.size)
    (queue : Emit.Queue domain z (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss)
    (bytes : ∀ i, i < out.size → out[i]? = some (z (v 13 + i)))
    (call : Block.FinalCall u t (remaining ss))
    (hit : Link.AtPC text domain s fuel ZstdPC.emit t z) :
    residentResult domain v pc
      (if out.size+remaining ss = v 14 then
        (drain .empty ss).map fun final => out ++ final.data
       else none) s := by
  have site := ctx.drainSite h space buffers apart fit output call hit
  rw [← call.literals,← call.state] at queue
  obtain ⟨k,r,A,same,stable,ret,result⟩ :=
    Emit.coded run .empty hit site queue call.link (by rw [call.count]; exact Nat.le_refl _)
  have mem := ctx.codedSaved h saved call stable
  obtain ⟨p,held,status,back⟩ := Block.zstdFinalAfterEmit ret ctx.input.toStack ctx.call.link
    (call.toFixed.keep same) mem.spills
  obtain ⟨b,kept,flag,done⟩ :=
    zstdAfterBlock h.toDirectEntry link ctx.args ctx.frame ctx.call held mem.outer back
  have pos := stable.position
  rw [call.output,ctx.call.output,call.count] at pos
  rw [blockResult,status,show stack v+16 = stack v+8+8 from rfl,pos] at flag
  rw [call.count,Emit.copyAll] at result
  cases decoded : drain .empty ss with
  | none =>
    rw [decoded] at result
    change r 10 = 0 at result
    rw [if_pos result] at flag
    rw [show (if out.size+remaining ss = v 14 then
      (none : Option ByteArray).map (fun last => out ++ last.data) else none) = none by simp]
    exact ⟨_,b,A,kept,flag,done⟩
  | some more =>
    rw [decoded] at result
    obtain ⟨ok,append,_⟩ := result
    rw [ok,if_neg (by decide : ¬(1:Nat) = 0)] at flag
    split
    · next full =>
      obtain ⟨len,all⟩ := written ctx h bytes call stable append
      rw [decide_eq_true full] at flag
      exact ⟨_,b,A,kept,flag,len.trans full,all,done⟩
    next short =>
      rw [decide_eq_false short] at flag
      exact ⟨_,b,A,kept,flag,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
