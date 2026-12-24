import WalkOperandSwitch

/-! Six packed operand families use ordinary framing, including
  READ and SIGHASH on the two sides of the table bounds check. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Shared (text bytes : List Nat) (addr start : Nat) (l : Base.Site) : Prop where
  scanner : Base.Scanner text bytes addr l
  exit_ : ScanExit text start
  call : BaseCall (loadLinked text 0) (start+459) l
  check : ∀ w, runSegment (loadLinked text 0) rv 1 (start+463) w =
    .tail (address (start+545)) w

def sharedFamily (n : Nat) := n = 0 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 13 ∨ n = 14

variable {domain : Nat → Prop} {v : Registers} {pc p len pos start d addr : Nat}
  {m : RAM} {s : Cpu} {text bytes : List Nat} {bs wire : List UInt8} {b : UInt8} {l : Base.Site}

theorem shared_route (family : sharedFamily (b.toNat / 16)) :
    handler b = 206 ∧ operandPC (b.toNat / 16) = 459 ∧ b ≠ 0xcf ∧
      ∃ atom : Wire.CScanBase.Atom, b.toNat / 16 = atom.family := by
  have ne : b ≠ 0xcf := by
    intro eq
    rw [eq] at family
    exact (by unfold sharedFamily; decide : ¬ sharedFamily 12) family
  have loop : b ≠ 0x50 := by
    intro eq
    rw [eq] at family
    exact (by unfold sharedFamily; decide : ¬ sharedFamily 5) family
  rw [handler, if_neg loop, if_neg ne]
  refine ⟨?_, ?_, ne, ?_⟩
  · rcases family with h | h | h | h | h | h <;> rw [h] <;> rfl
  · rcases family with h | h | h | h | h | h <;> rw [h] <;> rfl
  rcases family with h | h | h | h | h | h
  · exact ⟨.read, h⟩
  · exact ⟨.joinBits, h⟩
  · exact ⟨.join, h⟩
  · exact ⟨.path, h⟩
  · exact ⟨.sighash, h⟩
  · exact ⟨.chain, h⟩

theorem shared_physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : sharedFamily (b.toNat / 16)) :
    ReleaseRange.physical dir current depth b bs = Wire.frame b bs := by
  have other : b.toNat / 16 ≠ 1 ∧ b.toNat / 16 ≠ 2 ∧ b.toNat / 16 ≠ 3 ∧
      b.toNat / 16 ≠ 5 ∧ b.toNat / 16 ≠ 9 ∧ b.toNat / 16 ≠ 10 ∧
      b.toNat / 16 ≠ 11 ∧ b.toNat / 16 ≠ 12 := by unfold sharedFamily at family; omega
  have ctrl : b ≠ 0x5c ∧ b ≠ 0x5d ∧ b ≠ 0x5e ∧ b ≠ 0x53 := by
    have notFive := other.2.2.2.1
    exact ⟨fun e => notFive (by rw [e]; rfl), fun e => notFive (by rw [e]; rfl),
      fun e => notFive (by rw [e]; rfl), fun e => notFive (by rw [e]; rfl)⟩
  obtain ⟨one,two,three,five,nine,ten,eleven,twelve⟩ := other
  obtain ⟨c,d,e,branch⟩ := ctrl
  cases eq : Wire.frame b bs <;>
    simp [ReleaseRange.physical, ReleaseControl.frame, one, two, three, five, nine, ten,
      eleven, twelve, c, d, e, branch, eq] <;> rfl

theorem Shared.scan (code : Shared text bytes addr start l)
    (switch : OperandSwitch text bytes addr start) (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (family : sharedFamily (b.toNat / 16)) :
    OperandStep text domain s v pc p len m (Wire.frame b bs) := by
  obtain ⟨handler_, shared, ordinary, atom, op⟩ := shared_route family
  obtain ⟨_, _, frame, rd, upper, hit⟩ := switch.scan headers entry ram h input scan
    bound field pointer pool rom handler_
  rw [shared] at hit
  have same : Outside v (consumed v len b bs m) m := h.consumedOutside
  obtain ⟨_, _, _, live, changed, out, back⟩ := code.call.run code.scanner hit frame h
    (h.afterHeader input) (rom.keep same).toRodata rom.safe rd upper atom op ordinary
  have status := back.then_tail headers.image (by decide) (code.check _)
  exact out.step (changed.trans same) (fun _ => code.exit_.packed status live)

theorem Shared.preflight (code : Shared text bytes addr start l)
    (switch : OperandSwitch text bytes addr start) (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (family : sharedFamily (b.toNat / 16))
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read, shared_physical dir current _ family]
  exact code.scan switch headers entry ram h input scan bound field pointer pool rom family

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
