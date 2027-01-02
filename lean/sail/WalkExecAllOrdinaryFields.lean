import WalkEffectScan
import WalkHashSkip
import WalkDigits
import WalkReduction
import WalkSliceScan
import WalkPolicyPhysical

/-! Separate the execution routes for ordinary packed instructions.
  Each route records the operand facts needed after the common debit.
  The grouped ALU checks the full slot before inspecting selector bits. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseControl CSource.ReleaseFrame

variable {b kind : UInt8} {args tail rest : Bytes} {n : Nat}

theorem baseRoute (b : UInt8) :
    handler b = 215 ↔ b.toNat / 16 ∈ [0,3,4,7,9,10,12,14] ∧ b ≠ 0xcf := by
  exact (by decide +kernel : ∀ i : Fin 256, let h := UInt8.ofFin i
    handler h = 215 ↔ h.toNat / 16 ∈ [0,3,4,7,9,10,12,14] ∧ h ≠ 0xcf) b.toFin

theorem effectRoute (ok : Effect.handles b) : handler b = 179 := by
  rw [handler, if_neg ok.2.1, if_neg ok.2.2.2.1, ok.1]
  rfl

namespace Replay

inductive BaseOperands (b : UInt8) (args rest : Bytes) : Prop where
  | shared (family : sharedFamily (b.toNat / 16))
      (read : Wire.frame b (args ++ rest) = some (.op args rest))
  | slice (family : b.toNat / 16 = 3)
      (read : Slice.frame (args ++ rest) = some (.op args rest))
  | sighash (family : b.toNat / 16 = 13) (width : args.length = 1)
  | bits (family : b.toNat / 16 = 4) (width : args.length = 3)
  | path (family : b.toNat / 16 = 7) (width : args.length = pathWidth (args ++ rest))
  | chain (family : b.toNat / 16 = 14)
      (read : chainFrame (args ++ rest) = some (.op args rest))
  | digits (family : b.toNat / 16 = 9)
      (width : args.length = digitsRest ((args ++ rest).headD 0) + 1)
  | reduction (family : b.toNat / 16 = 10)
      (read : reductionFrame (args ++ rest) = some (.op args rest))
  | equal (family : b.toNat / 16 = 12) (live : b ≠ 0xcf)
      (read : ReleaseEqualFields.frame b (args ++ rest) = some (.op args rest))

inductive ConstantPath (b : UInt8) : Bytes → Bytes → Prop where
  | literal {tag : UInt8} {tail rest : Bytes} (route : handler b = 89)
      (family : b.toNat / 16 = 2) (plain : tag ≠ 255)
      (frame : ReleaseConstantFields.frame ((tag::tail) ++ rest) = some (.op (tag::tail) rest)) :
      ConstantPath b (tag::tail) rest
  | special {tag : UInt8} {rest : Bytes} (family : b.toNat / 16 = 13)
      (valid : 48 ≤ tag.toNat ∧ tag.toNat ≤ 54) : ConstantPath b [tag] rest

inductive OrdinaryRoute (b : UInt8) : Bytes → Bytes → Prop where
  | alu {x y : UInt8} {rest : Bytes} (family : b.toNat / 16 = 8)
      (assigned : Extensions.Alu.slot x y < 996) : OrdinaryRoute b [x,y] rest
  | extension {args rest : Bytes} {op : Extensions.Opcode}
      (selected : Extensions.opcode b (args ++ rest) = some op) (nonChain : op ≠ .chain)
      (fields : op.frame (b.toNat % 16) (args ++ rest) = some (.op args rest)) :
      OrdinaryRoute b args rest
  | base {args rest : Bytes} (route : handler b = 215) (fields : BaseOperands b args rest) :
      OrdinaryRoute b args rest
  | constant {args rest : Bytes} (path : ConstantPath b args rest) : OrdinaryRoute b args rest
  | unary {tag : UInt8} {tail rest : Bytes} (family : b.toNat / 16 = 13)
      (valid : tag.toNat ≤ 47 ∨ 80 ≤ tag.toNat)
      (width : tail.length = if 80 ≤ tag.toNat ∧ tag % 16 = 15 then 1 else 0) :
      OrdinaryRoute b (tag::tail) rest
  | shortSchnorr {x y : UInt8} {rest : Bytes} (short : b = 0x54) : OrdinaryRoute b [x,y] rest
  | effect {args rest : Bytes} {kind : UInt8} (route : handler b = 179) (family : Effect.handles b)
      (assigned : ReleaseEffectFields.kind b = some kind)
      (read : ReleaseEffectFields.frame kind (args ++ rest) = some (.op args rest)) :
      OrdinaryRoute b args rest
  | slice {kind : UInt8} {form : ReleaseSliceFields.Form} {ops rest : Bytes} (route : handler b = 241) (family : b.toNat / 16 = 11)
      (target : PackedPolicy.target kind = 390) (tag : ReleaseSliceFields.policyForm kind = some form)
      (read : ReleaseSliceFields.frame form [kind] (ops ++ rest) = some (.op (kind::ops) rest)) :
      OrdinaryRoute b (kind::ops) rest
  | product {kind : UInt8} {ops rest : Bytes} (route : handler b = 241) (family : b.toNat / 16 = 11)
      (target : PackedPolicy.target kind = 384) (product : ReleaseProduct.handles kind = true)
      (width : (kind::ops).length = ReleaseProduct.width kind) :
      OrdinaryRoute b (kind::ops) rest
  | policy {kind : UInt8} {ops rest : Bytes} (route : handler b = 241) (family : b.toNat / 16 = 11)
      (target : PackedPolicy.target kind = 621)
      (width : ops.length = (scanPolicyFormat kind).toNat) : OrdinaryRoute b (kind::ops) rest

theorem fixedWidth (read : Wire.fixed n tail = some (.op args rest)) : args.length = n := by
  rw [Wire.CPolicyFrame.fixed_prefix] at read
  split at read
  · cases read
    exact (List.length_take ..).trans (Nat.min_eq_left (by assumption))
  contradiction

private theorem policyWidth (target : PackedPolicy.target kind = 621)
    (read : ReleaseControl.policy b kind tail = some (.op args rest)) :
    args.length = 1 + (scanPolicyFormat kind).toNat := by
  rw [PackedPolicy.standard target] at read
  have small : (scanPolicyFormat kind).toNat < 4 :=
    (show ∀ i : Fin 256, PackedPolicy.target (UInt8.ofFin i) = 621 →
        (scanPolicyFormat (UInt8.ofFin i)).toNat < 4 by decide +kernel) kind.toFin target
  generalize (scanPolicyFormat kind).toNat = k at *
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> exact fixedWidth read

private theorem policyArgs (split : kind::tail = args ++ rest) (positive : 0 < args.length) :
    ∃ ops, args = kind::ops ∧ tail = ops ++ rest := by
  cases args with
  | nil => contradiction
  | cons k ops =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj split
    exact ⟨ops, rfl, rfl⟩

theorem OrdinaryRoute.ofPolicy (family : b.toNat / 16 = 11)
    (live : policyMarker kind.toNat = false) (other : ¬(64 ≤ kind.toNat ∧ kind.toNat ≤ 166))
    (read : ReleaseControl.policy b kind tail = some (.op args rest)) (split : kind::tail = args ++ rest) :
    OrdinaryRoute b args rest := by
  have route : handler b = 241 := by
    rw [handler, if_neg (no_control (by omega)).1, if_neg (no_extended (by rw [family]; decide) (no_cf (by omega))), family]
    rfl
  cases tag : ReleaseSliceFields.policyForm kind with
  | some form =>
    have target : PackedPolicy.target kind = 390 := by simp [PackedPolicy.target, tag]
    simp only [ReleaseControl.policy, tag] at read
    obtain ⟨ops, _, _, eq, suffix, _⟩ := ReleaseSliceFields.operands read
    cases eq
    rw [suffix] at read
    exact .slice route family target tag read
  | none =>
    cases product : ReleaseProduct.handles kind with
    | true =>
      have target : PackedPolicy.target kind = 384 := by simp [PackedPolicy.target, tag, product]
      rw [PackedPolicy.product_frame target] at read
      have width := fixedWidth read
      have pos : 0 < args.length := by rw [width]; unfold ReleaseProduct.width; omega
      obtain ⟨_, rfl, _⟩ := policyArgs split pos
      exact .product route family target product width
    | false =>
      have target : PackedPolicy.target kind = 621 := by
        simp [PackedPolicy.target, tag, product, live, other]
      have width := policyWidth target read
      obtain ⟨ops, rfl, _⟩ := policyArgs split (by omega)
      rw [List.length_cons] at width
      exact .policy route family target (by omega)

end Replay

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
