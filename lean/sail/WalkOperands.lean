import WalkSliceScan
import WalkEqualScan
import WalkReduction
import WalkHashSkip
import WalkDigits

/-! Packed base-family preflight and immediate markers. PATH and CHAIN
  borrow the leading tag without advancing the operand reader. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Operands (text bytes : List Nat) (addr start : Nat) (l : Base.Site)
    (eqPC slicePC : Nat) : Prop where
  switch : OperandSwitch text bytes addr start
  shared : Shared text bytes addr start l
  digits : Digits text start l.byte l.take
  joinBits : JoinBits text start l.take
  hash : HashSkip text start l
  reduction : Reduction text start l.byte l.take
  equal : Equality.Reader text start eqPC l.byte l.take
  slice : Slice.Reader text start slicePC l.take

variable {domain : Nat → Prop} {v : Registers} {pc p len pos start d addr eqPC slicePC : Nat}
  {m : RAM} {s : Cpu} {text bytes : List Nat} {bs wire : List UInt8} {b : UInt8} {l : Base.Site}

abbrev ordinaryOperand (b : UInt8) :=
  b.toNat / 16 ≠ 2 ∧ b.toNat / 16 ≠ 5 ∧ b.toNat / 16 ≠ 11 ∧ ¬ extended b ∧
    b.toNat / 16 ≠ 8 ∧ b.toNat / 16 ≠ 13

theorem Operands.routes (code : Operands text bytes addr start l eqPC slicePC)
    (other : ordinaryOperand b) :
    b.toNat / 16 = 15 ∨ sharedFamily (b.toNat / 16) ∨
      (b.toNat / 16 ∈ [3,7,14] ∧ handler b = 215) ∨ Special text start b bs := by
  have all : b.toNat / 16 = 15 ∨ sharedFamily (b.toNat / 16) ∨
      (b.toNat / 16 ∈ [3,7,14] ∧ handler b = 215) ∨ b.toNat / 16 = 4 ∨
      b.toNat / 16 = 9 ∨ b.toNat / 16 = 10 ∨ (b.toNat / 16 = 12 ∧ b ≠ 0xcf) :=
    (show ∀ i : Fin 256, let h := UInt8.ofFin i
      ordinaryOperand h →
        i.val / 16 = 15 ∨ sharedFamily (i.val / 16) ∨
        (i.val / 16 ∈ [3,7,14] ∧ handler h = 215) ∨ i.val / 16 = 4 ∨
        i.val / 16 = 9 ∨ i.val / 16 = 10 ∨ (i.val / 16 = 12 ∧ h ≠ 0xcf) by
      unfold sharedFamily
      decide +kernel) b.toFin other
  refine all.imp_right fun groups => groups.imp_right fun rest => rest.imp_right ?_
  rintro (h | h | h | ⟨h,assigned⟩)
  · exact code.joinBits.rule h
  · exact code.digits.rule h
  · exact code.reduction.rule h
  · exact code.equal.rule h assigned

theorem Operands.scan (code : Operands text bytes addr start l eqPC slicePC)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m)
    (other : ordinaryOperand b)
    (nonnull : b.toNat / 16 = 3 → p ≠ 0)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  rcases code.routes (bs := bs) other with marked | shared | ⟨family, route⟩ | special
  · have route : handler b = 170 :=
      (show ∀ i : Fin 256, i.val / 16 = 15 → handler (UInt8.ofFin i) = 170 by
        decide +kernel) b.toFin marked
    have done := headers.scanHeader entry ram h input scan
      rom.toRodata rom.protectedTable
    rw [Routed, if_pos route] at done
    have mem : b.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15] := by rw [marked]; decide
    rw [ReleaseRange.physical, Extensions.reader, ordinary_opcode mem (no_cf (by rw [marked]; decide))]
    simp only [Extensions.Packing.scan_reserved marked, done.1 dir current depth]
    exact ⟨_, h.consumedOutside, done.2⟩
  · have read : b.toNat / 16 = 0 := shared
    have mem : b.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15] := by rw [read]; decide
    rw [ReleaseRange.physical, Extensions.reader, ordinary_opcode mem (no_cf (by rw [read]; decide))]
    simp only [Extensions.Packing.scan_ordinary mem, read]
    change OperandStep text domain s v pc p len m
      (ReleaseRange.physical ReleaseControl.frame dir current depth b bs)
    rw [shared_physical dir current depth shared]
    exact code.shared.scan code.switch headers entry ram h input scan
      rom shared
  · obtain ⟨_, _, frame, rd, _, peek, hit⟩ := code.switch.scan headers entry ram h input scan
      rom route
    simp only [List.mem_cons, List.not_mem_nil, or_false] at family
    rcases family with family | family | family <;> rw [family] at hit
    · rw [Slice.physical dir current depth family]
      exact code.slice.run h hit frame (h.afterHeader input) h.consumedOutside rd (nonnull family)
    · rw [pathPhysical dir current depth family]
      exact code.hash.scanPath hit frame h (h.afterHeader input) h.consumedOutside rd peek
    rw [chainPhysical dir current depth family]
    exact code.hash.scanChain code.shared.scanner hit frame h (h.afterHeader input)
      h.consumedOutside rd peek rom
  exact special.scan code.switch headers entry ram h input scan rom
    dir current depth

theorem Operands.preflight (code : Operands text bytes addr start l eqPC slicePC)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m)
    (other : ordinaryOperand b)
    (nonnull : b.toNat / 16 = 3 → p ≠ 0)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-4016 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical Extensions.reader dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  exact code.scan headers entry ram h input scan rom other nonnull
    dir current _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
