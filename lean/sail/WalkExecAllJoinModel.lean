import WalkExecAllConstantModel
import WalkExecAllOrdinaryFields
import ExecSegmentModel
import ExecJoinRead

/-! The count byte delimits exactly the selector list. The decoder
  returns a possibly shortened bank, which the final write observes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ExtensionOp.Join

theorem joinFields {b : UInt8} {args rest : Bytes}
    (read : Extensions.Opcode.join.frame (b.toNat%16) (args++rest) = some (.op args rest)) :
    ∃ count tags, args = count::tags ∧ count.toNat%128 = tags.length := by
  cases args with
  | nil =>
    cases rest with
    | nil => contradiction
    | cons c rest =>
      have size := fixedWidth (n := 1+c.toNat%128) (tail := c::rest)
        (args := []) (rest := c::rest) read
      simp at size
      omega
  | cons c tags =>
    have size := fixedWidth (n := 1+c.toNat%128) (tail := (c::tags)++rest)
      (args := c::tags) (rest := rest) read
    rw [List.length_cons] at size
    exact ⟨c, tags, rfl, by omega⟩

def joinResult (ord : Option Nat) (b count : UInt8) (tags : Bytes) (st : State) :=
  (SegmentOp.decode ord tags st).bind fun (xs, after) =>
    if xs.all (fun x => x.length ≤ 520) then
      pricedWrite after b (combine count xs) (VM.units (combine count xs).length)
    else none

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

private theorem selectedJoin {b : UInt8} (family : b.toNat / 16 = 6) (args : Bytes) :
    Extensions.opcode b args = some .join := by
  have eq : Extensions.opcode b [] = some .join :=
    (show ∀ i : Fin 256, i.val / 16 = 6 → Extensions.opcode (UInt8.ofFin i) [] = some .join by
      decide +kernel) b.toFin family
  rw [← eq]
  unfold Extensions.opcode
  simp only [family, show ¬(6:Nat) = 11 by decide, show ¬(6:Nat) = 2 by decide, ↓reduceIte]

theorem joinModel (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (ords : List Nat)
    (pos : Nat) (b count : UInt8) (tags : Bytes) (st : State)
    (family : b.toNat/16 = 6) (width : count.toNat%128 = tags.length) (clean : st.code = []) :
    (Extensions.services ctx host).ordinary ords pos b (count::tags) st =
      joinResult ords.head? b count tags st := by
  have decode : ReleaseMachine.segmentList ords.head? (count.toNat%128) {st with code := tags} =
      SegmentOp.decode ords.head? tags st := by
    rw [width, ← SegmentOp.decode.release, clean, List.append_nil]
  simp only [Extensions.services, selectedJoin family, ReleaseMachine.framed, StateT.run,
    Extensions.Opcode.perform, Extensions.StreamingSha.join, Extensions.StreamingSha.readParts,
    ReleaseMachine.codeByte, joinResult, bind, StateT.bind, pure, Option.bind_some, decode]
  cases ok : SegmentOp.decode ords.head? tags st with
  | none => rfl
  | some pair =>
    obtain ⟨xs, after⟩ := pair
    have empty := decodedClean clean ok
    by_cases bounded : xs.all (fun v => decide (v.length ≤ 520)) = true
    · have merged : (if decide (128 ≤ count.toNat) then Extensions.StreamingSha.frameParts xs else xs).flatten =
          combine count xs := by
        by_cases flag : 128 ≤ count.toNat <;> simp [combine, flag]
      simp only [Option.bind_some, pricedWrite, guard, bounded, ↓reduceIte, pure, StateT.pure,
        ReleaseMachine.debit, ← List.length_flatten, merged]
      by_cases fits : (combine count xs).length ≤ 520
      · simp only [fits, ↓reduceIte, pure, StateT.pure, Option.bind_some]
        by_cases funded : VM.units (combine count xs).length ≤ after.remaining
        · simp only [funded, ↓reduceIte, Option.bind_some]
          let pay := {after with remaining := after.remaining - VM.units (combine count xs).length}
          have same : {pay with code := []} = pay := by unfold pay; rw [← empty]
          have write := writeValue.store pay b (combine count xs) fits
          rw [same] at write
          exact write
        simp only [funded, ↓reduceIte]
        rfl
      simp only [fits, ↓reduceIte]
      rfl
    simp only [Option.bind_some, bounded, guard]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
