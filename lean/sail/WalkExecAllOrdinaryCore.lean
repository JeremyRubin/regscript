import WalkExecAllOrdinarySteps
import WalkExecAllPairModel
import RegScript.CPolicyBytes
import ExecPolicyArithResultCode

/-! Apply ordinary handler proofs to the actual byte prefix supplied
  by the scanner. The core covers MOVE, NOT, SIZE, paired predicates, byte
  operations, single-result arithmetic, constants, VERIFY and both
  reserved effects. Other families provide their own local steps. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.ReleaseFrame

variable {e : Main} {k : Scope} {pos loops : Nat} {b kind : UInt8} {tail args rest : Bytes}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {data : Payload}

structure OrdinaryCore (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) : Prop where
  move : ∀ {k pos b sel rest}, b.toNat / 16 = 11 →
    OrdinaryStep e data effects defs k pos b [0x15,sel] rest
  negate : ∀ {k pos b sel rest}, b.toNat / 16 = 11 →
    OrdinaryStep e data effects defs k pos b [10,sel] rest
  size : ∀ {k pos b sel rest}, b.toNat / 16 = 11 →
    OrdinaryStep e data effects defs k pos b [11,sel] rest
  pair : ∀ {k pos b kind l r rest}, b.toNat / 16 = 11 → PairPredicate kind →
    OrdinaryStep e data effects defs k pos b [kind,l,r] rest
  byteOp : ∀ {k pos b kind l r rest}, b.toNat / 16 = 11 →
    OrdinaryStep e data effects defs k pos b (VM.CPolicyBytes.args kind l r) rest
  arith : ∀ {k pos b kind l r rest}, b.toNat / 16 = 11 → PolicyOp.Arith.Simple kind →
    OrdinaryStep e data effects defs k pos b [kind,l,r] rest
  verify : ∀ {k pos sel rest}, OrdinaryStep e data effects defs k pos 0x52 [sel] rest
  reserved : ∀ {k pos b x rest}, IsReserved b → OrdinaryStep e data effects defs k pos b [x] rest
  constant : ∀ {k pos b args rest}, handler b = 78 → b.toNat / 16 = 2 →
    ReleaseConstantFields.frame (args ++ rest) = some (.op args rest) →
    ReleaseConstantFields.Shape args → OrdinaryStep e data effects defs k pos b args rest

/-- MOVE, NOT and SIZE use a single selector. -/
def SingleSelector (kind : UInt8) : Prop :=
  kind = 0x15 ∨ kind = 10 ∨ kind = 11

def ByteSelector (kind : UInt8) : Prop :=
  ∃ op : VM.CPolicyBytes.Kind, kind = op.code

structure OrdinaryOther (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) : Prop where
  base : ∀ {k pos b args rest}, handler b = 206 → BaseOperands b args rest →
    OrdinaryStep e data effects defs k pos b args rest
  effect : ∀ {k pos b kind args rest}, handler b = 226 → Effect.handles b →
    ReleaseEffectFields.kind b = some kind → b ≠ 0x52 → ¬ IsReserved b →
    ReleaseEffectFields.frame kind (args ++ rest) = some (.op args rest) →
    OrdinaryStep e data effects defs k pos b args rest
  slice : ∀ {k pos b kind form ops rest}, handler b = 270 → b.toNat / 16 = 11 →
    PackedPolicy.target kind = 286 → ReleaseSliceFields.policyForm kind = some form →
    ReleaseSliceFields.frame form [kind] (ops ++ rest) = some (.op (kind::ops) rest) →
    OrdinaryStep e data effects defs k pos b (kind::ops) rest
  product : ∀ {k pos b kind ops rest}, handler b = 270 → b.toNat / 16 = 11 →
    PackedPolicy.target kind = 454 → ReleaseProduct.handles kind = true →
    (kind::ops).length = ReleaseProduct.width kind →
    OrdinaryStep e data effects defs k pos b (kind::ops) rest
  policy : ∀ {k pos b kind ops rest}, handler b = 270 → b.toNat / 16 = 11 →
    PackedPolicy.target kind = 564 → ¬SingleSelector kind → ¬PairPredicate kind →
    ¬PolicyOp.Arith.Simple kind → ¬ByteSelector kind →
    ops.length = (scanPolicyFormat kind).toNat →
    OrdinaryStep e data effects defs k pos b (kind::ops) rest

private theorem oneEffect (assigned : ReleaseEffectFields.kind b = some kind)
    (single : b = 0x52 ∨ IsReserved b)
    (read : ReleaseEffectFields.frame kind (args ++ rest) = some (.op args rest)) :
    ∃ x, args = [x] := by
  have short : kind ≠ 0x23 := by
    rintro rfl
    rcases single with rfl | rfl | rfl <;> contradiction
  unfold ReleaseEffectFields.frame at read
  rw [if_pos short] at read
  exact List.length_eq_one_iff.mp (fixedWidth read)

theorem OrdinaryCore.applyRoute (core : OrdinaryCore e data effects defs)
    (other : OrdinaryOther e data effects defs) (route : OrdinaryRoute b args rest) :
    OrdinaryStep e data effects defs k pos b args rest := by
  cases route with
  | base go fields => exact other.base go fields
  | constant go family read shape => exact core.constant go family read shape
  | effect go family assigned read =>
    by_cases verify : b = 0x52
    · obtain ⟨x, rfl⟩ := oneEffect assigned (.inl verify) read
      subst b
      exact core.verify
    by_cases reserved : IsReserved b
    · obtain ⟨x, rfl⟩ := oneEffect assigned (.inr reserved) read
      exact core.reserved reserved
    exact other.effect go family assigned verify reserved read
  | slice go family target tag read => exact other.slice go family target tag read
  | product go family target product width => exact other.product go family target product width
  | @policy kind ops rest go family target width =>
    by_cases single : SingleSelector kind
    · have one : (scanPolicyFormat kind).toNat = 1 := by
        rcases single with rfl | rfl | rfl <;> rfl
      obtain ⟨sel, rfl⟩ := List.length_eq_one_iff.mp (width.trans one)
      rcases single with rfl | rfl | rfl
      · exact core.move family
      · exact core.negate family
      exact core.size family
    have operands (two : (scanPolicyFormat kind).toNat = 2) : ∃ l r, ops = [l,r] := by
      have len := width.trans two
      cases ops with
      | nil => contradiction
      | cons l tail =>
        obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj len)
        exact ⟨l, r, rfl⟩
    by_cases pair : PairPredicate kind
    · obtain ⟨l, r, rfl⟩ := operands (by rcases pair with rfl | rfl | rfl <;> rfl)
      exact core.pair family pair
    by_cases arith : PolicyOp.Arith.Simple kind
    · obtain ⟨l, r, rfl⟩ := operands (by rcases arith with rfl | rfl | rfl | rfl <;> rfl)
      exact core.arith family arith
    by_cases byteOp : ByteSelector kind
    · obtain ⟨op, rfl⟩ := byteOp
      have size : (scanPolicyFormat op.code).toNat = (if op.binary then 2 else 1) := by
        cases op <;> rfl
      rw [size] at width
      cases binary : op.binary <;> rw [binary] at width
      · obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp width
        simpa only [VM.CPolicyBytes.args, binary, Bool.false_eq_true, ↓reduceIte] using
          core.byteOp (kind := op) (l := l) (r := 0) (k := k) (pos := pos) (rest := rest) family
      cases ops with
      | nil => contradiction
      | cons l tail =>
        obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj width)
        simpa only [VM.CPolicyBytes.args, binary, ↓reduceIte] using
          core.byteOp (kind := op) (l := l) (r := r) (k := k) (pos := pos) (rest := rest) family
    exact other.policy go family target single pair arith byteOp width

theorem OrdinaryCore.step (core : OrdinaryCore e data effects defs)
    (other : OrdinaryOther e data effects defs)
    (read : frame e.dir none loops b tail = some (.ordinary (.op args rest))) :
    PaidStep e (invariant e data) effects defs k pos b tail (effects.ordinary k.ids pos b args)
      (e.live (invariant e data) k (pos+1+args.length) rest) := by
  obtain ⟨rfl, route⟩ := decodeOrdinary read
  exact core.applyRoute other route

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
