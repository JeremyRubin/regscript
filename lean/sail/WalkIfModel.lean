import WalkIfCode
import RegScript.CSource.Physical.ActiveHeader

/-! The size fields are canonical. Use the physical partition to recover
  the start PC, then bound the two arms in the order the code uses. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Conditional

open Native.Scan

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start byte compact fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs rest wire : List UInt8} {fs : List Saved}
  {n pos yes no d addr : Nat} {cond : UInt8} {bytes : List Nat}

abbrev Answer := Wire.PreflightResult ⊕ State

def pushed (pos len yes no : Nat) (fs : List Saved) : State :=
  ⟨pos, pos+yes, ⟨false, pos+yes+no, len⟩::fs⟩

def arms (len : Nat) (fs : List Saved) (yes no : Nat) (bs : List UInt8) : Answer :=
  if yes ≤ bs.length then
    if no ≤ bs.length-yes then .inr (pushed (len-bs.length) len yes no fs)
    else .inl .malformed
  else .inl .malformed

def second (len : Nat) (fs : List Saved) (yes : Nat) (bs : List UInt8) : Answer :=
  match VM.readCompact bs with
  | none => .inl .malformed
  | some (no, rest) => arms len fs yes no rest

def first (len : Nat) (fs : List Saved) (bs : List UInt8) : Answer :=
  match VM.readCompact bs with
  | none => .inl .malformed
  | some (yes, rest) => second len fs yes rest

def scan (len : Nat) (fs : List Saved) (bs : List UInt8) : Answer :=
  if 32 ≤ ifs fs then .inl .malformed
  else match bs with
    | [] => .inl .malformed
    | _::rest => first len fs rest

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) :
    ReleaseRange.physical Extensions.reader dir current n 0x53 bs = ReleaseControl.branch bs := by
  change ReleaseRange.physical ReleaseControl.frame dir current n 0x53 bs = _
  cases eq : ReleaseControl.branch bs <;>
    simp [ReleaseRange.physical, ReleaseControl.frame, eq] <;> rfl

private theorem span (bs : List UInt8) (k : Nat) :
    Wire.span k bs =
      if k ≤ bs.length then some (bs.take k, bs.drop k) else none := by
  by_cases good : k ≤ bs.length
  · simp [Wire.span, good]
  simp [Wire.span, good, Nat.min_eq_right (by omega : bs.length ≤ k),
    show bs.length ≠ k by omega]

private theorem positioned (dir : ReleaseControl.Directory) {size : Nat} {left right tail : List UInt8}
    (cursor : len-(0x53 :: bs : List UInt8).length = pos)
    (remaining : (0x53 :: bs : List UInt8).length ≤ len)
    (ok : ReleaseControl.branch bs = some (.branch cond size left right tail)) :
    pos+size = len-(left.length+right.length+tail.length) := by
  have part : ReleaseRange.physical Extensions.reader dir none 0 0x53 bs =
      some (.branch cond size left right tail) := (physical dir none).trans ok
  obtain ⟨pre, width, wireEq⟩ := ReleaseRange.partition Extensions.reader dir none 0 0x53 bs _ part
  rw [wireEq] at cursor remaining
  simp only [List.length_cons, List.length_append] at cursor remaining
  omega

theorem step (g : Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : g.read = ReleaseRange.physical Extensions.reader dir current)
    (wireAt : Native.rangeBytes wire pos len = 0x53 :: bs)
    (remaining : (0x53 :: bs : List UInt8).length ≤ len)
    (cursor : len-(0x53 :: bs : List UInt8).length = pos) :
    g.step wire ⟨pos, len, fs⟩ = scan len fs bs := by
  have active : pos ≠ len := by simp only [List.length_cons] at cursor remaining; omega
  simp only [Grammar.step, active, ↓reduceIte, wireAt, read, physical]
  cases bs with
  | nil => simp [ReleaseControl.branch, scan]
  | cons c sizes =>
    generalize parsed : ReleaseControl.branch (c::sizes) = out
    have computed := parsed
    simp only [ReleaseControl.branch, Option.bind_eq_bind, Option.bind] at parsed
    cases one : VM.readCompact sizes with
    | none =>
      rw [one] at parsed
      rw [← parsed]
      simp [scan, first, one]
    | some x =>
      obtain ⟨yes, rest⟩ := x
      rw [one] at parsed
      dsimp only at parsed
      cases two : VM.readCompact rest with
      | none =>
        rw [two] at parsed
        rw [← parsed]
        simp [scan, first, second, one, two]
      | some y =>
        obtain ⟨no, data⟩ := y
        rw [two] at parsed
        dsimp only at parsed
        by_cases valid : yes ≤ data.length
        · rw [span, if_pos valid] at parsed
          dsimp only at parsed
          by_cases fits : no ≤ data.length-yes
          · rw [span, if_pos (by rw [List.length_drop]; exact fits)] at parsed
            have eq : ReleaseControl.branch (c::sizes) = some (.branch c
                (1+1+Wire.compactWidth yes+Wire.compactWidth no)
                (data.take yes) ((data.drop yes).take no) ((data.drop yes).drop no)) :=
              computed.trans parsed.symm
            have here := positioned dir cursor remaining eq
            simp only [List.length_take, List.length_drop, Nat.min_eq_left valid,
              Nat.min_eq_left fits] at here
            have start : pos+(1+1+Wire.compactWidth yes+Wire.compactWidth no) =
                len-data.length := by omega
            rw [← parsed]
            simp [scan, first, second, one, two, arms, pushed, valid, fits, start]
          rw [span, if_neg (by rw [List.length_drop]; exact fits)] at parsed
          rw [← parsed]
          simp [scan, first, second, one, two, arms, valid, fits]
        rw [span, if_neg valid] at parsed
        rw [← parsed]
        simp [scan, first, second, one, two, arms, valid]

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
