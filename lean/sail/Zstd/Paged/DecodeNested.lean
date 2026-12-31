import Zstd.Paged.DecodeDispatch
import Zstd.Paged.DecodeCallsVerifier

/-! The decoder calls compressed_block on compressed payloads. For
    literals it zeroes the rest of the Literals record and stores
    the raw or repeated source, tag and decoded byte count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def blockPC (x : Nat) := if kind x = 2 then ZstdPC.block else ZstdPC.emit
def resumePC (x : Nat) := if kind x = 2 then ZstdPC.decode+58 else ZstdPC.decode+112

def literalRAM (w : Registers) (z : RAM) (data x : Nat) :=
  let empty := Link.fillBytes z (base w+16) 0 80
  let ptr := storeLE empty 8 (base w) (data+3)
  storeLE (storeLE ptr 4 (base w+8) (kind x)) 4 (base w+12) (size x)

def callRAM (w : Registers) (z : RAM) (data x : Nat) :=
  if kind x = 2 then z else literalRAM w z data x

def Accepted (x len count bound : Nat) :=
  Valid x len count ∧ (kind x ≠ 2 → size x ≤ bound)

structure Nested (w t : Registers) (data len count x bound : Nat) : Prop
    extends Chunk w t data len count x bound where
  link : t 1 = address (resumePC x)
  state : t 10 = base w+96
  block : kind x = 2 → t 11 = data+3 ∧ t 12 = size x ∧ t 13 = w 13 ∧ t 14 = bound
  literals : kind x ≠ 2 → t 11 = w 13 ∧ t 12 = base w ∧ t 13 = size x

def Preparing (domain : Nat → Prop) (mode : Mode) (v w : Registers) (a z : RAM)
    (data len count x bound : Nat) (s : Cpu) :=
  (¬Accepted x len count bound ∧ Back domain mode v w a 0 s) ∨
  Accepted x len count bound ∧ ∃ k r, Nested w r data len count x bound ∧
    Link.AtPC text domain s k (blockPC x) r (callRAM w z data x)

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {data len count x bound pos : Nat}

theorem callRAM.keep (w : Registers) (z : RAM) (data x : Nat) (i : Nat)
    (away : i < base w ∨ base w+96 ≤ i) : callRAM w z data x i = z i := by
  unfold callRAM
  split
  · rfl
  rw [literalRAM,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega),Link.fillBytes,if_neg (by omega)]

theorem Frame.nested (f : Frame v w a z) (ctx : Context domain mode v w) :
    Frame v w a (callRAM w z data x) := by
  have := ctx.top
  have := ctx.bounds
  exact f.keep (fun _ _ _ => callRAM.keep _ _ _ _ _ (.inr (by omega)))
    (fun _ _ _ => callRAM.keep _ _ _ _ _ (.inr (by omega))) ctx.room

theorem Accepted.literalFields (ok : Accepted x len count bound) (plain : kind x ≠ 2)
    (span : Span domain data len) (w : Registers) (z : RAM) :
    let b := callRAM w z data x
    kind x ≤ 1 ∧ readLE b 8 (base w) = data+3 ∧ readLE b 4 (base w+8) = kind x ∧
      readLE b 4 (base w+12) = size x ∧ ∀ i, base w+16 ≤ i → i < base w+96 → b i = 0 := by
  have := span.fits
  have := ok.1.2.1
  have := ok.1.size
  have := ok.1.2.2.1
  have small : kind x < 4 := Nat.mod_lt _ (by decide)
  simp only [callRAM,if_neg plain,literalRAM]
  refine ⟨by omega,?_,?_,read_store _ _ _ _ (by omega),?_⟩
  · refine Eq.trans (read_same _ _ ?_) (read_store (Link.fillBytes z (base w+16) 0 80) _
      _ _ (by omega))
    intro i lo hi
    rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  · refine Eq.trans (read_same _ _ ?_) (read_store
      (storeLE (Link.fillBytes z (base w+16) 0 80) 8 (base w) (data+3)) _ _ _ (by omega))
    exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
  intro i lo hi
  rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega),Link.fillBytes,if_pos (by omega)]
  rfl

private theorem blockKeep (op : Alu) (t : Registers) (addr : Nat) :
    Restores t (put (compressedRegs op t) 1 addr) := by
  intro i ne q
  have other : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 := by simp [volatile] at q; omega
  simp only [compressedRegs,put,ne,other,↓reduceIte]

theorem compressed (ctx : Context domain mode v w) (span : Span domain data len)
    (valid : Valid x len count) (bounded : bound ≤ 16384) (tag : kind x = 2)
    (chunk : Chunk w t data len count x bound)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+51) t z) :
    Preparing domain mode v w a z data len count x bound s := by
  have code : CallsCode (loadLinked text 0) ZstdPC.decode := zstd_paged_calls
  have := valid.2.1
  have := valid.size
  have := span.fits
  have := ctx.fits 13
  let r := put (compressedRegs rv t) 1 (address (ZstdPC.decode+58))
  have ready := hit.then_tail verifier_image (by decide) (code.block _ _)
  have back := ready.then_tail verifier_image (by decide) (Replay.direct_call code.compressed _)
  have kept : Chunk w r data len count x bound := chunk.call (blockKeep rv t _)
  unfold Preparing
  rw [blockPC,callRAM,if_pos tag,if_pos tag]
  refine .inr ⟨⟨valid,by simp [tag]⟩,_,r,⟨kept, ?_, ?_, ?_, by simp [tag]⟩,back⟩
  · rw [resumePC,if_pos tag]; rfl
  · change rv.plus (t 2) 96 = _
    rw [chunk.sp,ctx.add 96 (by decide)]
  intro _
  change rv.plus (t 19) 0 = _ ∧ rv.plus (t 18) 0 = _ ∧ rv.plus (t 8) 0 = _ ∧ rv.plus (t 20) 0 = _
  rw [chunk.src,chunk.sizeReg,chunk.out,chunk.maxBytes]
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
