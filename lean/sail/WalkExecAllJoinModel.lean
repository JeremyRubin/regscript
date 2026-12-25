import WalkExecAllConstantModel
import WalkExecAllOrdinaryFields
import ExecSegmentModel

/-! The count byte delimits exactly the selector list. The decoder
  returns a possibly shortened bank, which the final write observes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem joinFields {b : UInt8} {args rest : Bytes}
    (initial : BaseOperands b args rest) (family : b.toNat/16 = 6) :
    ∃ count tags, args = count::tags ∧ count.toNat = tags.length := by
  have read : Wire.vector 0 (args++rest) = some (.op args rest) := by
    cases initial with
    | shared _ read =>
      simpa [Wire.frame, family] using read
    | _ => omega
  cases args with
  | nil =>
    cases rest with
    | nil => contradiction
    | cons c rest =>
      have size := fixedWidth (n := 0+1+c.toNat) (tail := c::rest)
        (args := []) (rest := c::rest) read
      simp at size
      omega
  | cons c tags =>
    have size := fixedWidth (n := 0+1+c.toNat) (tail := (c::tags)++rest)
      (args := c::tags) (rest := rest) read
    rw [List.length_cons] at size
    exact ⟨c, tags, rfl, by omega⟩

def joinResult (ord : Option Nat) (b : UInt8) (tags : Bytes) (st : State) :=
  (SegmentOp.decode ord tags st).bind fun (xs, after) =>
    pricedWrite after b xs.flatten (VM.units xs.flatten.length)

structure JoinEffects (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b count : UInt8) (tags : Bytes) (st : State),
    b.toNat/16 = 6 → count.toNat = tags.length → st.code = [] →
    effects.ordinary ords pos b (count::tags) st = joinResult ords.head? b tags st

private theorem decodedClean {ord : Option Nat} {tags : Bytes} {st after : State} {xs : List Bytes}
    (clean : st.code = []) (ok : SegmentOp.decode ord tags st = some (xs, after)) :
    after.code = [] := by
  unfold SegmentOp.decode at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨⟨_, _⟩, _, last⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at last
  split at last <;> try contradiction
  cases last
  exact clean

theorem JoinEffects.store (ord : Option Nat) (b count : UInt8) (tags : Bytes) (st : State)
    (width : count.toNat = tags.length) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let xs ← ReleaseMachine.segments ord
        guard (xs.flatten.length ≤ 520)
        ReleaseMachine.debit (VM.units xs.flatten.length)
        ReleaseMachine.write (b.toNat % 16) xs.flatten : ReleaseMachine.Op Unit)
          {st with code := count::tags}
      guard u.code.isEmpty
      return u) = joinResult ord b tags st := by
  have decode : ReleaseMachine.segments ord {st with code := count::tags} =
      SegmentOp.decode ord tags st := by
    change ReleaseMachine.segmentList ord count.toNat {st with code := tags} = _
    rw [width, ← SegmentOp.decode.release, clean, List.append_nil]
  simp only [joinResult, bind, StateT.bind, decode]
  cases ok : SegmentOp.decode ord tags st with
  | none => rfl
  | some pair =>
    obtain ⟨xs, after⟩ := pair
    have empty := decodedClean clean ok
    simp only [Option.bind_some, pricedWrite, guard, ReleaseMachine.debit]
    by_cases fits : xs.flatten.length ≤ 520
    · simp only [fits, ↓reduceIte, pure, StateT.pure, Option.bind_some]
      by_cases funded : VM.units xs.flatten.length ≤ after.remaining
      · simp only [funded, ↓reduceIte, Option.bind_some]
        let pay := {after with remaining := after.remaining - VM.units xs.flatten.length}
        have same : {pay with code := []} = pay := by unfold pay; rw [← empty]
        have write := writeValue.store pay b xs.flatten fits
        rw [same] at write
        exact write
      simp only [funded, ↓reduceIte]
      rfl
    simp only [fits, ↓reduceIte]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
