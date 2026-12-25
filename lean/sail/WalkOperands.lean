import WalkSliceScan
import WalkHashScan
import WalkEqualScan
import WalkReduction
import WalkShared

/-! Packed base-family preflight and immediate markers. Only SLICE
  dereferences a pointer borrowed from the program in these handlers. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Operands (text bytes : List Nat) (addr start : Nat) (l : Base.Site)
    (hashPC eqPC slicePC : Nat) : Prop where
  switch : OperandSwitch text bytes addr start
  shared : Shared text bytes addr start l
  digits : Digits text start l.take
  reduction : Reduction text start l.byte l.take
  equal : Equality.Reader text start eqPC l.byte l.take
  hash : Hash.Reader text start hashPC l.byte l.take
  slice : Slice.Reader text start slicePC l.take

variable {domain : Nat → Prop} {v : Registers} {pc p len pos start d addr hashPC eqPC slicePC : Nat}
  {m : RAM} {s : Cpu} {text bytes : List Nat} {bs wire : List UInt8} {b : UInt8} {l : Base.Site}

theorem Operands.routes (code : Operands text bytes addr start l hashPC eqPC slicePC)
    (other : b.toNat / 16 ≠ 2 ∧ b.toNat / 16 ≠ 5 ∧ b.toNat / 16 ≠ 11) :
    handler b = 161 ∨ sharedFamily (b.toNat / 16) ∨
      (b.toNat / 16 = 3 ∧ handler b = 206) ∨ Special text start b bs := by
  have all : handler b = 161 ∨ sharedFamily (b.toNat / 16) ∨
      (b.toNat / 16 = 3 ∧ handler b = 206) ∨ b.toNat / 16 = 1 ∨ b.toNat / 16 = 9 ∨
      b.toNat / 16 = 10 ∨ (b.toNat / 16 = 12 ∧ b ≠ 0xcf) :=
    (show ∀ i : Fin 256, let h := UInt8.ofFin i
      i.val / 16 ≠ 2 ∧ i.val / 16 ≠ 5 ∧ i.val / 16 ≠ 11 →
        handler h = 161 ∨ sharedFamily (i.val / 16) ∨
        (i.val / 16 = 3 ∧ handler h = 206) ∨ i.val / 16 = 1 ∨ i.val / 16 = 9 ∨
        i.val / 16 = 10 ∨ (i.val / 16 = 12 ∧ h ≠ 0xcf) by
      unfold sharedFamily
      decide +kernel) b.toFin other
  refine all.imp_right fun groups => groups.imp_right fun rest => rest.imp_right ?_
  rintro (h | h | h | ⟨h,assigned⟩)
  · exact code.hash.rule h
  · exact code.digits.rule h
  · exact code.reduction.rule h
  · exact code.equal.rule h assigned

theorem Operands.scan (code : Operands text bytes addr start l hashPC eqPC slicePC)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m)
    (other : b.toNat / 16 ≠ 2 ∧ b.toNat / 16 ≠ 5 ∧ b.toNat / 16 ≠ 11)
    (nonnull : b.toNat / 16 = 3 → p ≠ 0)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical dir current depth b bs) := by
  rcases code.routes (bs := bs) other with marked | shared | ⟨family, route⟩ | special
  · have done := headers.toPacked.scan entry ram h input bound field pointer pool scan
      rom.toRodata rom.protectedTable
    rw [Routed, if_pos marked] at done
    rw [ReleaseRange.physical, done.1 dir current depth]
    exact ⟨_, h.consumedOutside, done.2⟩
  · rw [shared_physical dir current depth shared]
    exact code.shared.scan code.switch headers entry ram h input scan bound field pointer pool
      rom shared
  · obtain ⟨_, _, frame, rd, _, hit⟩ := code.switch.scan headers entry ram h input scan
      bound field pointer pool rom route
    rw [family] at hit
    rw [Slice.physical dir current depth family]
    exact code.slice.run h hit frame (h.afterHeader input) h.consumedOutside rd (nonnull family)
  exact special.scan code.switch headers entry ram h input scan bound field pointer pool rom
    dir current depth

theorem Operands.preflight (code : Operands text bytes addr start l hashPC eqPC slicePC)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m)
    (other : b.toNat / 16 ≠ 2 ∧ b.toNat / 16 ≠ 5 ∧ b.toNat / 16 ≠ 11)
    (nonnull : b.toNat / 16 = 3 → p ≠ 0)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  exact code.scan headers entry ram h input scan bound field pointer pool rom other nonnull
    dir current _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
