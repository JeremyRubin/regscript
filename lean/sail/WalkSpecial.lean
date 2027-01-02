import WalkTake

/-! A specialized packed scan receives the active reader in a2.
  Discharge dispatch, frame restoration and range arithmetic once. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Parses (text : List Nat) (site : Nat) (bs : List UInt8) (result : Option Wire.Frame) :=
  ∀ ⦃domain : Nat → Prop⦄ ⦃s : Cpu⦄ ⦃fuel pc p len : Nat⦄ ⦃v w : Registers⦄ ⦃a m : RAM⦄,
    Link.AtPC text domain s fuel site w a → Frame domain v pc w a →
    Caller domain v pc p len → OperandReader (v 12) p len a bs → Outside v a m →
    w 12 = v 12 → OperandStep text domain s v pc p len m result

structure Special (text : List Nat) (start : Nat) (b : UInt8) (bs : List UInt8) : Prop where
  route : handler b = 215
  run : ∀ dir current depth, Parses text (start + operandPC (b.toNat / 16)) bs
    (ReleaseRange.physical Extensions.reader dir current depth b bs)

variable {domain : Nat → Prop} {v : Registers} {pc p len pos start d addr : Nat}
  {m : RAM} {s : Cpu} {text bytes : List Nat} {bs wire : List UInt8} {b : UInt8}

theorem Special.scan (code : Special text start b bs)
    (switch : OperandSwitch text bytes addr start) (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  obtain ⟨_, _, frame, rd, _, _, hit⟩ := switch.scan headers entry ram h input scan
    rom code.route
  exact code.run dir current depth hit frame h (h.afterHeader input) h.consumedOutside rd

theorem Special.preflight (code : Special text start b bs)
    (switch : OperandSwitch text bytes addr start) (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-4016 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical Extensions.reader dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  exact code.scan switch headers entry ram h input scan rom dir current _

theorem no_control (other : b.toNat / 16 ≠ 5) :
    b ≠ 0x50 ∧ b ≠ 0x5c ∧ b ≠ 0x5d ∧ b ≠ 0x5e ∧ b ≠ 0x53 := by
  repeat' first | constructor | (intro eq; exact other (by rw [eq]; rfl))

theorem no_cf (other : b.toNat / 16 ≠ 12) : b ≠ 0xcf :=
  fun eq => other (by rw [eq]; rfl)

theorem no_extended (family : b.toNat / 16 ∈ [2, 4, 9, 10, 11, 12]) (free : b ≠ 0xcf) :
    ¬ extended b :=
  (show ∀ j : Fin 256, let a := UInt8.ofFin j
    a.toNat / 16 ∈ [2, 4, 9, 10, 11, 12] → a ≠ 0xcf → ¬ extended a by
    decide +kernel) b.toFin family free

theorem ordinary_opcode (family : b.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15])
    (free : b ≠ 0xcf) (xs : List UInt8) : Extensions.opcode b xs = none := by
  have empty : Extensions.opcode b [] = none ∧ b.toNat / 16 ≠ 11 ∧ b.toNat / 16 ≠ 13 :=
    (show ∀ j : Fin 256, let x := UInt8.ofFin j
      x.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15] → x ≠ 0xcf →
      Extensions.opcode x [] = none ∧ x.toNat / 16 ≠ 11 ∧ x.toNat / 16 ≠ 13 by
        decide +kernel) b.toFin family free
  simpa [Extensions.opcode, empty.2.1, empty.2.2] using empty.1

structure JoinBits (text : List Nat) (start take : Nat) : Prop extends TailTake text start take where
  setup : ∀ op w, runSegment (loadLinked text 0) op 3 (start+534) w =
    .tail (address (start+542)) (put (put w 11 (op.plus 0 3)) 10 (op.plus (w 12) 0))

theorem JoinBits.run {take : Nat} (code : JoinBits text start take) :
    Parses text (start+534) bs (Wire.fixed 3 bs) := by
  intro domain s fuel pc p len v w a m hit frame h input same rd
  have first := hit.then_tail code.leaf.toImage (by decide) (code.setup rv w)
  refine code.toTailTake.run first ((frame.write 11 _ (by decide)).write 10 _ (by decide))
    h input same ?_ rfl
  change rv.plus (w 12) 0 = v 12
  rw [rd]
  exact Nat.mod_eq_of_lt (h.fits 12)

theorem JoinBits.rule {take : Nat} (code : JoinBits text start take)
    (family : b.toNat / 16 = 4) : Special text start b bs := by
  obtain ⟨loop, _, _, _, _⟩ := no_control (b := b) (by rw [family]; decide)
  have ff := no_cf (b := b) (by rw [family]; decide)
  constructor
  · rw [handler, if_neg loop, if_neg (no_extended (by rw [family]; decide) ff), family]; rfl
  intro dir current depth
  have eq : ReleaseRange.physical Extensions.reader dir current depth b bs = Wire.fixed 3 bs := by
    have mem : b.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15] := by rw [family]; decide
    rw [ReleaseRange.physical, Extensions.reader, ordinary_opcode mem ff]
    simp only [Extensions.Packing.scan_ordinary mem, family, ↓reduceIte]
    cases Wire.fixed 3 bs <;> rfl
  rw [eq, family]
  exact code.run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
