import WalkDirectoryImage
import VerifierTake

/-! Both the routine pass and the final main span call rs_take on the
  same reader. A successful request writes just a pointer, length and
  updated absolute cursor, including when the requested size is zero. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}
variable {program : List UInt8} {cost size key value : Nat}
variable {take pos len dest back : Nat}

def programReader (v : Registers) := v 2+10064

structure ProgramReader (v : Registers) (m : RAM) (origin pos len : Nat) : Prop where
  pointer : readLE m 8 (programReader v) = origin
  size : readLE m 8 (programReader v+8) = len
  index : readLE m 8 (programReader v+16) = pos
  valid : pos ≤ len

def SpanChanges (v : Registers) (dest : Nat) (a m : RAM) :=
  ∀ k, (k < dest ∨ dest+16 ≤ k) → (k < v 2+10080 ∨ v 2+10088 ≤ k) → a k = m k

structure Taken (v : Registers) (m a : RAM) (origin pos len dest n : Nat) : Prop where
  reader : ProgramReader v a origin (pos+n) len
  pointer : readLE a 8 dest = origin+pos
  size : readLE a 8 (dest+8) = n
  outside : SpanChanges v dest a m

theorem ProgramReader.request (reader : ProgramReader v m origin pos len)
    (leaf : Link.Leaf text take rsTakeBytes) (hit : Link.AtPC text domain s fuel take w m)
    (link : w 1 = address back) (rd : w 10 = programReader v) (amount : w 11 = n)
    (out : w 12 = dest) (mapped : Mapped domain 10088 (v 2)) (stack : v 2+10088 < 2^64)
    (fits : origin+len < 2^64) (before : dest+16 ≤ programReader v) :
    ∃ t, Link.AtPC text domain s (fuel+18) back t
      (Take.after m (programReader v) dest origin pos n (len-pos)) ∧
      Preserved w t ∧ t 10 = (if n ≤ len-pos then 1 else 0) := by
  obtain ⟨cpu, steps, entry, memory⟩ := hit
  have room : programReader v+24 < 2^64 := stack
  have := reader.valid
  have limit : pos+(len-pos) = len := by omega
  have result := verifier_take leaf entry memory link (by omega) (by omega)
    (show pos+(len-pos) < 2^64 by omega) (by omega)
    (by rw [rd]; intro k lo hi; unfold programReader at *; exact mapped k (by omega) hi)
    (data := origin) (by rw [rd]; exact reader.pointer) (by rw [rd, limit]; exact reader.size)
    (by rw [rd]; exact reader.index)
  rw [rd, amount, out] at result
  obtain ⟨t, abi, one, cpu', more, done⟩ := result
  exact ⟨t, ⟨cpu', steps.append more, done⟩, abi, one⟩

theorem ProgramReader.borrow (reader : ProgramReader v m origin pos len)
    (leaf : Link.Leaf text take rsTakeBytes) (hit : Link.AtPC text domain s fuel take w m)
    (link : w 1 = address back) (rd : w 10 = programReader v) (amount : w 11 = n)
    (out : w 12 = dest) (mapped : Mapped domain 10088 (v 2)) (stack : v 2+10088 < 2^64)
    (nonnull : origin ≠ 0) (fits : origin+len < 2^64)
    (place : dest ≠ 0) (before : dest+16 ≤ programReader v) (valid : pos+n ≤ len) :
    ∃ t a, Link.AtPC text domain s (fuel+18) back t a ∧ Preserved w t ∧ t 10 = 1 ∧
      Taken v m a origin pos len dest n := by
  have good : n ≤ len-pos := by omega
  obtain ⟨t, hit', abi, one⟩ :=
    reader.request leaf hit link rd amount out mapped stack fits before
  rw [if_pos good] at one
  let a := Take.after m (programReader v) dest origin pos n (len-pos)
  have outside : SpanChanges v dest a m :=
    fun k dst idx => Take.outside _ _ _ _ _ _ _ _ idx (.inr dst)
  have span := Take.span (rd := programReader v) m origin
    (show pos+(len-pos) < 2^64 by omega) good place (.inl before)
  rw [RVReader.borrowed, if_neg nonnull, Nat.mod_eq_of_lt (by omega)] at span
  refine ⟨t, a, hit', abi, one, ⟨?_, span.1, span.2, outside⟩⟩
  refine ⟨(read_same _ _ ?_).trans reader.pointer, (read_same _ _ ?_).trans reader.size,
    Take.cursor _ _ _ _ (show pos+(len-pos) < 2^64 by omega) good, valid⟩
  all_goals
    intro k lo hi
    apply outside k <;> unfold programReader at * <;> omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
