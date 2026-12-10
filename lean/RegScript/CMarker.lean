import RegScript.NativeReceipt

namespace RegScript.Native
open Wire VM

/-- Every immediate success-marker header is a fixed point of this selector. -/
@[export regscript_marker_header]
def markerHeader (choice : UInt8) : UInt8 :=
  let family := choice / 16
  if family == 2 || family == 8 || family == 15 || (family == 5 && choice != 0x50)
  then choice else 0xcf

set_option maxRecDepth 8000 in
private theorem marker_frame (choice : UInt8) (tail : Bytes) :
    frame (markerHeader choice) tail = some .success := by
  have all : ∀ n : Fin 256, frame (markerHeader n.val.toUInt8) tail = some .success := by
    repeat' refine Fin.forall_fin_succ.mpr ⟨?_, ?_⟩
    all_goals first | rfl | exact fun i => i.elim0
  simpa only [Nat.toUInt8, UInt8.ofNat_toNat] using all ⟨choice.toNat, choice.toNat_lt⟩

theorem marker_leaf (choice : UInt8) (tail stream : Bytes) (ctx : Context) (budget : Nat) :
    evalLeaf ctx (markerHeader choice :: tail) stream budget = some .marker := by
  simp [evalLeaf, scan, scanRange, marker_frame]

theorem empty_leaf (stream : Bytes) (ctx : Context) (budget : Nat) :
    evalLeaf ctx [] stream budget = if stream.isEmpty then some (.normal budget) else none := by
  cases stream <;> rfl

/-- Zero denotes rejection. Each admitted marker or empty program spends no work. -/
@[export regscript_prefix_remaining]
def prefixRemaining (budget : UInt32) (admitted emptyProgram emptyStream : Bool) : UInt32 :=
  if admitted && (!emptyProgram || emptyStream) then budget else 0

theorem prefix_receipt (auth : Envelope → Option Context) (e : Envelope) (work : UInt32)
    (funding : work.toNat = if Host.witnessSize e.items ≤ 4000000 then
      Host.workBudget (Host.witnessSize e.items) else 0)
    (depth : e.siblings.length % 32 = 0 ∧ e.siblings.length ≤ 4096)
    (program : e.program = [] ∨ ∃ choice tail, e.program = markerHeader choice :: tail) :
    verifyEnvelope auth e.items =
      let remaining := prefixRemaining work (auth e).isSome e.program.isEmpty e.stream.isEmpty
      ⟨remaining != 0, 0, remaining.toNat⟩ := by
  by_cases cap : Host.witnessSize e.items ≤ 4000000
  · have prepared : admitEnvelope auth e.items = (auth e).map (Prod.mk e) := by
      cases service : auth e <;> simp [admitEnvelope, envelope_items, cap, guard, depth, service]
    have agree (ctx : Context) (stream : Bytes) (budget : Nat) :=
      Execute.evalLeaf_eq ctx e.program stream budget (Nat.le_trans e.program_le_size cap)
    rw [if_pos cap] at funding
    have nonzero : work ≠ 0 := by intro h; subst work; simp [Host.workBudget] at funding <;> omega
    cases service : auth e with
    | none => simp [verifyEnvelope, prepared, service, Receipt.ofLeaf, prefixRemaining]
    | some ctx =>
      simp only [verifyEnvelope, prepared, service, Option.map_some, bind, Option.bind_some, agree]
      rcases program with empty | ⟨choice, tail, marker⟩
      · cases e.stream <;>
          simp [empty, empty_leaf, Receipt.ofLeaf, prefixRemaining, nonzero, funding]
      · simp [marker, marker_leaf, Receipt.ofLeaf, prefixRemaining, nonzero, funding]
  · have zero : work = 0 := UInt32.toNat_inj.mp (by simpa [cap] using funding)
    subst work
    simp [verifyEnvelope, admitEnvelope, cap, guard, failure, Receipt.ofLeaf, prefixRemaining]

end RegScript.Native
