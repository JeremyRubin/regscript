import Zstd.Paged.DecodeCalls

/-! A failed nested call returns immediately. The last block succeeds
    only when both the input and the output have been exhausted. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def nextData (data x : Nat) := data+3+payload x
def remaining (len x : Nat) := len-3-payload x

def Continue (domain : Nat → Prop) (mode : Mode) (v w : Registers) (a z : RAM)
    (data len count x status pos : Nat) (s : Cpu) :=
  if status = 0 then Back domain mode v w a 0 s
  else if x%2 = 0 then ∃ k u,
    Loop w u (nextData data x) (remaining len x) (count-1) ∧
    Link.AtPC text domain s k (ZstdPC.decode+64) u z
  else BackAt domain mode v w a z (decide (remaining len x = 0 ∧ pos = v 14)).toNat s

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {data len count x bound pos : Nat}

private theorem sameSize (pos n : Nat) (small : n ≤ 4000000) (bound : pos ≤ n) :
    rv.ltU (rv.xor (rv.signed 32 pos) (rv.signed 32 n)) 1 = (decide (pos = n)).toNat := by
  have zero : pos ^^^ n = 0 ↔ pos = n := by
    constructor
    · intro h
      have eq := congrArg (fun x => x ^^^ n) h
      simpa [Nat.xor_assoc] using eq
    rintro rfl
    exact Nat.xor_self _
  rw [show rv.signed 32 pos = pos from if_pos (by omega),
    show rv.signed 32 n = n from if_pos (by omega)]
  simp only [rv, sltu, Nat.lt_one_iff, zero]
  by_cases eq : pos = n <;> simp [eq]

private theorem finishBlock (ctx : Context domain mode v w) (frame : Frame v w a z)
    (output : Position w z (v 14) pos) (core : Core w t)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+125) t z) :
    BackAt domain mode v w a z (decide (t 12 = 0 ∧ pos = v 14)).toNat s := by
  have code : CallsCode (loadLinked text 0) ZstdPC.decode := zstd_paged_calls
  have final := code.final rv t
  by_cases empty : t 12 = 0
  case neg =>
    rw [if_neg empty] at final
    simp only [empty,false_and,decide_false]
    exact frame.rejectAt ctx core.toFixed (hit.then_tail verifier_image (by decide) final)
  rw [if_pos empty] at final
  have check := hit.then_tail verifier_image (by decide) final
  have := ctx.bounds
  let p := rv.signed 32 pos
  let n := rv.signed 32 (v 14)
  let b := put (put (put (put t 10 p) 11 n) 10 (rv.xor p n)) 10 (decide (pos = v 14)).toNat
  have hold : Fixed w b := by
    unfold b
    repeat first | exact core.toFixed | refine Fixed.update ?_ (by decide)
  have done : Link.AtPC text domain s (fuel+1+5) (ZstdPC.decode+127) b z := by
    apply check.then_segment verifier_image (k := 5) (by decide)
    rw [← Verifier.code,zstd_resident.check,core.out,
      show rv.plus (w 13) 8 = w 13+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => ctx.output i (by omega) (by omega)) output.position ?_
    rw [show rv.plus (w 13) 12 = w 13+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => ctx.output i (by omega) (by omega)) output.size ?_
    dsimp only
    rw [sameSize pos _ ctx.cap.2 output.fits]
    exact Link.Reaches.tail _ _ _ _
  simp only [empty,true_and]
  exact frame.popAt ctx hold done

private theorem update (op : Alu) (r : Registers) (core : Core w r) :
    let u := nextRegs op r
    Core w u ∧ u 19 = op.plus (r 19) (r 27) ∧ u 12 = op.minus (r 9) (r 27) ∧
      u 22 = op.addWord (r 22) (2^64-1) ∧ u 10 = op.mask (r 26) 1 := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  unfold nextRegs
  repeat first | exact core | refine Core.update ?_ (by decide)

private theorem afterSuccess (ctx : Context domain mode v w) (frame : Frame v w a z)
    (span : Span domain data len) (valid : Valid x len count) (small : count ≤ 4000000)
    (chunk : Chunk w t data len count x bound) (output : Position w z (v 14) pos)
    (status : t 10 ≠ 0) (hit : Link.AtPC text domain s fuel (ZstdPC.decode+59) t z) :
    Continue domain mode v w a z data len count x (t 10) pos s := by
  have code : CallsCode (loadLinked text 0) ZstdPC.decode := zstd_paged_calls
  have := span.fits
  have := valid.2.1
  have := valid.bytes
  let u := nextRegs rv t
  obtain ⟨core,src,rest,blocks,bit⟩ := update rv t chunk.toCore
  rw [chunk.src,chunk.bytes,show rv.plus (data+3) (payload x) = nextData data x from
    Nat.mod_eq_of_lt (by omega)] at src
  have diff : rv.minus (len-3) (payload x) = remaining len x := by
    change sub (len-3) (payload x) = _
    unfold sub remaining
    omega
  rw [chunk.rest,chunk.bytes,diff] at rest
  rw [chunk.blocks,wordDec (Nat.pos_of_ne_zero valid.1) small rfl] at blocks
  rw [lowBit,chunk.last] at bit
  have step := code.next rv t
  dsimp only at step
  rw [bit] at step
  rw [Continue,if_neg status]
  split
  · rename_i more
    rw [if_neg (by omega)] at step
    exact ⟨_,u,⟨core,src,rest,blocks⟩,hit.then_tail verifier_image (by decide) step⟩
  rename_i last
  rw [if_pos last] at step
  have finish := finishBlock ctx frame output core (hit.then_tail verifier_image (by decide) step)
  rw [rest] at finish
  exact finish

theorem resume (ctx : Context domain mode v w) (frame : Frame v w a z)
    (span : Span domain data len) (ok : Accepted x len count bound) (small : count ≤ 4000000)
    (nested : Nested w t data len count x bound) (hold : Preserved t u)
    (output : u 10 ≠ 0 → Position w z (v 14) pos)
    (hit : Link.AtPC text domain s fuel (resumePC x) u z) :
    Continue domain mode v w a z data len count x (u 10) pos s := by
  have code : CallsCode (loadLinked text 0) ZstdPC.decode := zstd_paged_calls
  have chunk := nested.toChunk.call (fun i _ => hold i)
  by_cases fail : u 10 = 0
  · have done : ∃ k, Link.AtPC text domain s k (ZstdPC.decode+127) u z := by
      unfold resumePC at hit
      split at hit
      · have status := code.status rv u
        rw [if_pos fail] at status
        exact ⟨_, hit.then_tail verifier_image (by decide) status⟩
      have emitted := code.emitted rv u
      rw [if_neg (by omega)] at emitted
      have rejected := hit.then_tail verifier_image (by decide) emitted
      exact ⟨_, rejected.then_tail verifier_image (by decide) (code.failure _ _)⟩
    obtain ⟨_,back⟩ := done
    rw [Continue,if_pos fail,← fail]
    exact frame.pop ctx chunk.toFixed back
  have next : Link.AtPC text domain s (fuel+1) (ZstdPC.decode+59) u z := by
    unfold resumePC at hit
    split at hit
    · have status := code.status rv u
      rw [if_neg fail] at status
      exact hit.then_tail verifier_image (by decide) status
    have emitted := code.emitted rv u
    rw [if_pos fail] at emitted
    exact hit.then_tail verifier_image (by decide) emitted
  exact afterSuccess ctx frame span ok.1 small chunk (output fail) fail next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
