import WalkExecAllOrdinarySteps
import WalkExecAllPairModel
import RegScript.CPolicyBytes
import ExecPolicyArithResultCode

/-! Apply ordinary handler proofs to the actual byte prefix supplied
  by the scanner. The grouped ALU consumes exactly two physical bytes.
  Unary byte operations and conversions use the policy reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.ReleaseFrame

variable {e : Main} {k : Scope} {pos loops : Nat} {b kind : UInt8} {tail args rest : Bytes}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {data : Payload}

structure OrdinaryCore (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) : Prop where
  alu : ∀ {k pos b x y rest}, b.toNat / 16 = 8 → Extensions.Alu.slot x y < 996 →
    OrdinaryStep e data effects defs k pos b [x,y] rest
  unary : ∀ {k pos b tag tail rest}, b.toNat / 16 = 13 → 80 ≤ UInt8.toNat tag →
    List.length tail = (if tag % 16 = 15 then 1 else 0) →
    OrdinaryStep e data effects defs k pos b (tag::tail) rest
  stream : ∀ {k pos b kind rest}, b.toNat / 16 = 11 → (kind = 1 ∨ kind = 42 ∨ kind = 43) →
    OrdinaryStep e data effects defs k pos b [kind] rest
  product : ∀ {k pos b kind ops rest}, b.toNat / 16 = 11 →
    PackedPolicy.target kind = 384 → ReleaseProduct.handles kind = true →
    (kind::ops).length = ReleaseProduct.width kind →
    OrdinaryStep e data effects defs k pos b (kind::ops) rest
  verify : ∀ {k pos sel rest}, OrdinaryStep e data effects defs k pos 0x52 [sel] rest
  constant : ∀ {k pos b args rest}, ConstantPath b args rest →
    OrdinaryStep e data effects defs k pos b args rest

private theorem policyCases (target : PackedPolicy.target kind = 621) :
    (kind = 1 ∨ kind = 42 ∨ kind = 43) ∨ kind = 36 :=
  (show ∀ i : Fin 256, let c := UInt8.ofFin i
      PackedPolicy.target c = 621 → (c = 1 ∨ c = 42 ∨ c = 43) ∨ c = 36
    by decide +kernel) kind.toFin target

def ExtensionBody (svc : Link.Services) (e : Main) (data : Payload)
    (effects : ReleaseControl.Effects State) (defs : List Routine) :=
  ∀ {k pos b args rest op}, Extensions.opcode b (args ++ rest) = some op → op ≠ .chain →
    op.frame (b.toNat % 16) (args ++ rest) = some (.op args rest) →
    ServiceOrdinaryStep svc e data effects defs k pos b args rest

structure OrdinaryOther (svc : Link.Services) (e : Main) (data : Payload)
    (effects : ReleaseControl.Effects State)
    (defs : List Routine) : Prop where
  extension : ExtensionBody svc e data effects defs
  base : ∀ {k pos b args rest}, handler b = 215 → BaseOperands b args rest →
    ServiceOrdinaryStep svc e data effects defs k pos b args rest
  sighash : ∀ {k pos b tag rest}, b.toNat / 16 = 13 → UInt8.toNat tag ≤ 47 →
    ServiceOrdinaryStep svc e data effects defs k pos b [tag] rest
  effect : ∀ {k pos b kind args rest}, handler b = 179 → Effect.handles b →
    ReleaseEffectFields.kind b = some kind → b ≠ 0x52 →
    ReleaseEffectFields.frame kind (args ++ rest) = some (.op args rest) →
    ServiceOrdinaryStep svc e data effects defs k pos b args rest
  slice : ∀ {k pos b kind form ops rest}, handler b = 241 → b.toNat / 16 = 11 →
    PackedPolicy.target kind = 390 → ReleaseSliceFields.policyForm kind = some form →
    ReleaseSliceFields.frame form [kind] (ops ++ rest) = some (.op (kind::ops) rest) →
    OrdinaryStep e data effects defs k pos b (kind::ops) rest
  shortSchnorr : ∀ {k pos x y rest},
    ServiceOrdinaryStep svc e data effects defs k pos 0x54 [x,y] rest
  schnorr : ∀ {k pos b ops rest}, handler b = 241 → b.toNat / 16 = 11 →
    ops.length = 3 →
    ServiceOrdinaryStep svc e data effects defs k pos b (36::ops) rest

private theorem oneEffect (assigned : ReleaseEffectFields.kind b = some kind)
    (single : b = 0x52)
    (read : ReleaseEffectFields.frame kind (args ++ rest) = some (.op args rest)) :
    ∃ x, args = [x] := by
  have short : kind ≠ 0x23 := by
    rintro rfl
    subst b
    contradiction
  unfold ReleaseEffectFields.frame at read
  rw [if_pos short] at read
  exact List.length_eq_one_iff.mp (fixedWidth read)

variable {svc : Link.Services}

theorem OrdinaryCore.applyRoute (core : OrdinaryCore e data effects defs)
    (other : OrdinaryOther svc e data effects defs) (route : OrdinaryRoute b args rest) :
    ServiceOrdinaryStep svc e data effects defs k pos b args rest := by
  cases route with
  | alu family slot => exact PaidStep.services (core.alu family slot)
  | extension selected nonChain fields => exact other.extension selected nonChain fields
  | base go fields => exact other.base go fields
  | constant path => exact PaidStep.services (core.constant path)
  | @unary tag tail rest family valid width =>
    rcases valid with low | high
    · rw [if_neg (by omega)] at width
      obtain rfl := List.length_eq_zero_iff.mp width
      exact other.sighash family low
    simp only [high, true_and] at width
    exact PaidStep.services (core.unary family high width)
  | shortSchnorr short => subst b; exact other.shortSchnorr
  | effect go family assigned read =>
    by_cases verify : b = 0x52
    · obtain ⟨x, rfl⟩ := oneEffect assigned verify read
      subst b
      exact PaidStep.services core.verify
    exact other.effect go family assigned verify read
  | slice go family target tag read => exact PaidStep.services (other.slice go family target tag read)
  | product _ family target product width =>
    exact PaidStep.services (core.product family target product width)
  | @policy kind ops rest go family target width =>
    rcases policyCases target with stream | rfl
    · have zero : (scanPolicyFormat kind).toNat = 0 := by
        rcases stream with rfl | rfl | rfl <;> rfl
      have empty := List.length_eq_zero_iff.mp (width.trans zero)
      subst ops
      apply PaidStep.services
      exact core.stream family stream
    intro st s a z work calls cursor w paid
    exact other.schnorr go family width paid

theorem OrdinaryCore.step (core : OrdinaryCore e data effects defs)
    (other : OrdinaryOther svc e data effects defs)
    (read : Extensions.reader e.dir none loops b tail = some (.ordinary (.op args rest))) :
    ServicePaidStep svc e (invariant e data) effects defs k pos b tail (effects.ordinary k.ids pos b args)
      (e.live (invariant e data) k (pos+1+args.length) rest) := by
  obtain ⟨rfl, route⟩ := decodeOrdinary read
  exact core.applyRoute other route

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
