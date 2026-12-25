import ExecSliceRange
import ExecSlicePad
import ExecSliceBits
import ExecSliceWrite
import WalkExecAllSliceModel

/-! Scalar range failures return before either memory callback.
  On a valid range both packed modes pass the same big-endian
  field to the writer, including zero-length selections. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseSliceFields VM
open WalkBatch.Preflight.Replay (sliceOut)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {slice writer pc fuel ptr pos : Nat} {f : Fields} {data : Bytes}

private theorem Padded.output {mode : Bool} {width pad len : Nat}
    (done : Padded text domain v pc slice m mode width pad len pos data s)
    (bits : BitsCode (loadLinked text 0) slice) (image : Link.Image text)
    (pointer : readLE m 8 (base v+256) = ptr) (borrow : SourceOp.Borrow domain m ptr data)
    (apart : data.length ≠ 0 → ptr+data.length ≤ base v ∨ v 2 ≤ ptr)
    (small : data.length ≤ 520) (max : width ≤ 255) (lenBound : len ≤ 255)
    (fits : pos*(if mode then 8 else 1)+len*(if mode then 8 else 1) ≤ 8*data.length)
    (room : len*(if mode then 8 else 1) ≤ 8*width)
    (padding : pad = width - units (len*(if mode then 8 else 1))) :
    ∃ k t a, Active domain v t pc a ∧ t 19 = width ∧
      (∀ i, i < base v ∨ v 2 ≤ i → a i = m i) ∧
      SourceOp.Borrow domain a (base v) (bigEndian (field (unsigned data) (8*data.length)
        (pos*(if mode then 8 else 1)) (len*(if mode then 8 else 1))) width) ∧
      Link.AtPC text domain s k (slice+221) t a := by
  obtain ⟨k, t, a, live, size, kept, path⟩ := done
  have := live.stack.top
  cases mode with
  | true =>
    simp only [↓reduceIte, units] at fits room padding path ⊢
    obtain ⟨value, hit⟩ := path
    rw [byteOutput_eq data pos len width (by omega) (by omega), show width-len = pad by omega]
    exact ⟨k, t, a, live, size, fun i away => kept i (by omega), value, hit⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at fits room padding path ⊢
    obtain ⟨padReg, startReg, bitsReg, zeros, hit⟩ := path
    have source : SourceOp.Borrow domain a ptr data := by
      apply borrow.keep
      intro i lo hi
      have := apart (by omega)
      exact kept i (by omega)
    have loc : readLE a 8 (base v+256) = ptr :=
      (read_same _ _ (fun i lo hi => kept i (by omega))).trans pointer
    obtain ⟨n, u, z, ready, amount, same, value, reached⟩ :=
      bits.run image hit live size padReg startReg bitsReg loc source apart fits small lenBound
        max padding (by unfold units; omega) zeros
    rw [bitOutput_eq data pos len width fits room, ← padding]
    exact ⟨n, u, z, ready, amount, fun i away =>
      (same i (by omega)).trans (kept i (by omega)), value, reached⟩

private theorem scalarOut (data : Bytes) (pos : Nat) (positive : 0 < f.width) :
    sliceOut data f.bytes pos f.length f.width =
      if pos*scale f+f.length*scale f > 8*data.length ∨ f.length*scale f > 8*f.width then none
      else some (bigEndian (field (unsigned data) (8*data.length)
        (pos*scale f) (f.length*scale f)) f.width) := by
  split
  · have no : ¬ (f.width > 0 ∧ f.length*scale f ≤ 8*f.width ∧
        pos*scale f+f.length*scale f ≤ 8*data.length) := by omega
    unfold scale at no
    simp [sliceOut, guard, failure, no]
  have ok : f.width > 0 ∧ f.length*scale f ≤ 8*f.width ∧
      pos*scale f+f.length*scale f ≤ 8*data.length := by omega
  unfold scale at ok ⊢
  simp [sliceOut, guard, ok]

theorem RangeCode.scalar (range : RangeCode (loadLinked text 0) slice)
    (pad : PadCode (loadLinked text 0) slice) (bits : BitsCode (loadLinked text 0) slice)
    (write : WriteCode (loadLinked text 0) slice writer)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+157) w m) (active : Active domain v w pc m)
    (width : w 20 = f.width) (length : w 18 = f.length) (start : w 21 = pos)
    (bytes : w 22 = f.bytes.toNat) (amount : w 19 = f.width) (status : w 10 = 1)
    (pointer : readLE m 8 (base v+256) = ptr) (sizeSlot : readLE m 8 (base v+264) = data.length)
    (borrow : SourceOp.Borrow domain m ptr data)
    (apart : data.length ≠ 0 → ptr+data.length ≤ base v ∨ v 2 ≤ ptr)
    (small : data.length ≤ 520) (bound : pos+f.length < 2^16)
    (positive : 0 < f.width) (max : f.width ≤ 255) (lenBound : f.length ≤ 255) :
    Link.ThroughMemory text domain (fun back =>
      match sliceOut data f.bytes pos f.length f.width with
      | none => PolicyOp.Answer text domain back v pc m false
      | some xs => ∃ u a, Write text domain back v u pc writer (slice+227) a (base v) xs ∧
          (∀ i, i < base v ∨ v 2 ≤ i → a i = m i)) s := by
  have result := range.run layout image hit active width length start bytes amount status sizeSlot
    small bound positive max
  rw [scalarOut data pos positive]
  by_cases bad : pos*scale f+f.length*scale f > 8*data.length ∨ f.length*scale f > 8*f.width
  · rw [if_pos bad] at result ⊢
    exact .done result
  rw [if_neg bad] at result ⊢
  obtain ⟨_, _, live, mode, widthReg, padding, len, off, first, count, next⟩ := result
  have fits : pos*scale f+f.length*scale f ≤ 8*data.length := by omega
  have room : f.length*scale f ≤ 8*f.width := by omega
  have prepared := pad.run image next live mode widthReg padding len off first count pointer
    borrow apart fits max lenBound rfl (by change units (f.length*scale f) ≤ _; unfold units; omega)
  apply prepared.map
  intro back done
  obtain ⟨_, _, a, ready, size, same, value, atWrite⟩ :=
    done.output bits image pointer borrow apart small max lenBound fits room rfl
  obtain ⟨u, args⟩ := write.fromStack image atWrite ready (by simp [size, bigEndian]) value
  exact ⟨u, a, args, same⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
