import WalkExecAllPairModel
import ExecPolicyArithResultCode
import RegScript.CPolicyBytes
import RegScript.Extensions.Instructions

/-! A grouped operand pair selects a policy operation without consuming
  another byte of program. Apply the existing policy effects to the
  decoded selectors and retain the original instruction offset. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Extensions.Alu VM.CPolicyBytes

def policyHeader (b : UInt8) := (0xb0 + b.toNat % 16).toUInt8

theorem policyHeader_fields (b : UInt8) :
    (policyHeader b).toNat / 16 = 11 ∧ (policyHeader b).toNat % 16 = b.toNat % 16 :=
  (show ∀ i : Fin 256, let h := policyHeader (UInt8.ofFin i)
    h.toNat / 16 = 11 ∧ h.toNat % 16 = i.val % 16 by decide +kernel) b.toFin

theorem writeValue_header (st : State) (b : UInt8) (xs : Bytes) :
    writeValue st (policyHeader b) xs = writeValue st b xs := by
  have copy : copyFile st.registers (policyHeader b) xs = copyFile st.registers b xs := by
    funext r
    simp only [copyFile, (policyHeader_fields b).2]
  simp only [writeValue, copy, (policyHeader_fields b).2]

theorem pricedWrite_header (st : State) (b : UInt8) (xs : Bytes) (cost : Nat) :
    pricedWrite st (policyHeader b) xs cost = pricedWrite st b xs cost := by
  simp only [pricedWrite, writeValue_header]

theorem aluCases {x y : UInt8} {args : Bytes} (ok : Extensions.Alu.decode x y = some args) :
    ∃ kind l r, args = [kind,l,r] ∧
      (PolicyOp.Arith.Simple kind ∨ PairPredicate kind ∨
       ∃ op : Kind, op.binary = true ∧ op.code = kind) := by
  unfold Extensions.Alu.decode at ok
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨entry, _, kind, found, read⟩ := ok
  obtain ⟨_,_,eq⟩ := read
  cases eq
  refine ⟨kind, _, _, rfl, ?_⟩
  have bound : entry / 256 < 10 := by
    exact (Array.getElem?_eq_some_iff.mp found).choose
  have choices : ∀ i : Fin 10, kinds[i.val]? = some kind →
      PolicyOp.Arith.Simple kind ∨ PairPredicate kind ∨
      ∃ op : Kind, op.binary = true ∧ op.code = kind := by
    intro i
    match i with
    | ⟨0, _⟩ => intro h; cases h; exact .inl (.inl rfl)
    | ⟨1, _⟩ => intro h; cases h; exact .inl (.inr (.inl rfl))
    | ⟨2, _⟩ => intro h; cases h; exact .inl (.inr (.inr (.inl rfl)))
    | ⟨3, _⟩ => intro h; cases h; exact .inl (.inr (.inr (.inr rfl)))
    | ⟨4, _⟩ => intro h; cases h; exact .inr (.inr ⟨.and,rfl,rfl⟩)
    | ⟨5, _⟩ => intro h; cases h; exact .inr (.inr ⟨.or,rfl,rfl⟩)
    | ⟨6, _⟩ => intro h; cases h; exact .inr (.inr ⟨.xor,rfl,rfl⟩)
    | ⟨7, _⟩ => intro h; cases h; exact .inr (.inl (.inl rfl))
    | ⟨8, _⟩ => intro h; cases h; exact .inr (.inl (.inr (.inl rfl)))
    | ⟨9, _⟩ => intro h; cases h; exact .inr (.inl (.inr (.inr rfl)))
  exact choices ⟨_,bound⟩ found

def AluEffects (effects : ReleaseControl.Effects State) :=
  ∀ (ords : List Nat) (pos : Nat) (b x y : UInt8) (st : State), b.toNat / 16 = 8 →
    effects.ordinary ords pos b [x,y] st = (Extensions.Alu.decode x y).bind fun args =>
      effects.ordinary ords pos (policyHeader b) args st

theorem AluEffects.release (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) : AluEffects ((Extensions.services ctx host).located dir) := by
  intro ords pos b x y st family
  have plain : Extensions.opcode b [x,y] = none := by
    have empty : Extensions.opcode b [] = none :=
      (show ∀ i : Fin 256, let h := UInt8.ofFin i
        h.toNat / 16 = 8 → Extensions.opcode h [] = none by decide +kernel) b.toFin family
    simpa [Extensions.opcode, family] using empty
  have short : b ≠ 0x54 := by rintro rfl; contradiction
  have expand : Extensions.Packing.operands b [x,y] = operands b [x,y] := by
    simp [Extensions.Packing.operands, short, family]
  simp only [ReleaseControl.Effects.located, Extensions.services, plain, expand,
    operands, family, ne_eq, not_true_eq_false, ↓reduceIte]
  cases read : Extensions.Alu.decode x y with
  | none => rfl
  | some args =>
    obtain ⟨k,l,r,rfl,kind⟩ := aluCases read
    have other : k ≠ 0x30 ∧ k ≠ 0x32 := by
      rcases kind with simple | pair | ⟨op,_,rfl⟩
      · rcases simple with rfl | rfl | rfl | rfl <;> decide
      · rcases pair with rfl | rfl | rfl <;> decide
      · cases op <;> decide
    have high := (policyHeader_fields b).1
    have ordinary : Extensions.opcode (policyHeader b) [k,l,r] = none := by
      have empty : Extensions.opcode (policyHeader b) [] = none :=
        (show ∀ i : Fin 256, let h := UInt8.ofFin i
          h.toNat / 16 = 11 → Extensions.opcode h [] = none by decide +kernel)
          (policyHeader b).toFin high
      simpa [Extensions.opcode, high, other.2] using empty
    have policy : Extensions.Packing.operands (policyHeader b) [k,l,r] =
        some (policyHeader b,[k,l,r]) := by
      have notShort : policyHeader b ≠ 0x54 := by intro eq; rw [eq] at high; contradiction
      simp [Extensions.Packing.operands, notShort, high]
    simp only [Option.bind_some, ordinary, policy]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
