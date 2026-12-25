import WalkExecAllConstantModel
import WalkExecAllOrdinaryFields
import ExecSegmentModel
import RegScript.Base

/-! HASH has a one- or two-byte header. The scanner delimits the tags
  without imposing the execution limit on selectors. The vector fee and
  logical block count use the bytes after expanding those selectors. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open ReleaseHashFields

theorem hashFields {b : UInt8} {args rest : Bytes}
    (initial : BaseOperands b args rest) (family : b.toNat/16 = 1) :
    ∃ width tags, ∀ tail : Bytes,
      read byte (args++tail) = some ((width,tags.length), tags++tail) := by
  have scanned : frame (args++rest) = some (.op args rest) := by
    cases initial with
    | hash _ hit => exact hit
    | shared other _ => unfold sharedFamily at other; omega
    | _ => omega
  obtain ⟨⟨⟨width,count⟩,tail⟩, head, hit⟩ := Option.bind_eq_some_iff.mp scanned
  have size := fixedWidth hit
  change args.length = headerSize count + count at size
  cases args with
  | nil => simp [headerSize] at size; split at size <;> omega
  | cons field tags =>
    rw [List.cons_append] at head
    by_cases short : 32 ≤ field.toNat
    · rw [ReleaseHashFields.inline _ _ short] at head
      cases head
      have := field.toNat_lt
      have fits : 1 ≤ field.toNat/32 ∧ field.toNat/32 ≤ 7 := by omega
      rw [List.length_cons, headerSize, if_pos fits] at size
      refine ⟨field.toNat%32+1, tags, fun tail => ?_⟩
      rw [List.cons_append, ReleaseHashFields.inline _ _ short,
        show tags.length = field.toNat/32 by omega]
    have long := Nat.lt_of_not_ge short
    cases tags with
    | nil =>
      rw [List.length_cons, List.length_nil, headerSize] at size
      split at size <;> omega
    | cons c tags =>
      rw [List.cons_append, ReleaseHashFields.extended _ _ _ long] at head
      split at head <;> try contradiction
      rename_i allowed
      cases head
      have large : ¬(1 ≤ c.toNat ∧ c.toNat ≤ 7) := by omega
      rw [List.length_cons, List.length_cons, headerSize, if_neg large] at size
      refine ⟨field.toNat+1, tags, fun tail => ?_⟩
      rw [List.cons_append, List.cons_append, ReleaseHashFields.extended _ _ _ long,
        if_pos allowed, show tags.length = c.toNat by omega]

def hashResult (ctx : VM.Context) (ord : Option Nat) (b : UInt8)
    (width : Nat) (tags : Bytes) (st : State) :=
  (SegmentOp.decode ord tags st).bind fun (parts, after) =>
    let n := parts.flatten.length
    let cost := VM.blocks n + VM.units parts.length
    if n ≤ 1024 then
      if cost ≤ after.remaining then
        (VM.hashN ctx width parts.flatten).bind fun out =>
          writeValue {after with
            remaining := after.remaining-cost,
            hashCalls := after.hashCalls+1, hashBlocks := after.hashBlocks+VM.blocks n} b out
      else none
    else none

structure HashEffects (ctx : VM.Context) (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (args : Bytes)
      (width : Nat) (tags : Bytes) (st : State),
    b.toNat/16 = 1 → read byte args = some ((width,tags.length),tags) → st.code = [] →
    effects.ordinary ords pos b args st = hashResult ctx ords.head? b width tags st

private theorem machineFields (st : State) (args : Bytes) :
    read ReleaseMachine.codeByte {st with code := args} =
      (read byte args).map fun (fields, tags) => (fields, {st with code := tags}) := by
  cases args with
  | nil => rfl
  | cons field rest =>
    simp only [ReleaseHashFields.read, bind, StateT.bind, byte, ReleaseMachine.codeByte,
      pure, Option.bind_some]
    split
    · rfl
    cases rest with
    | nil => rfl
    | cons c tags =>
      simp only [bind, StateT.bind, byte, ReleaseMachine.codeByte, pure, Option.bind_some, guard]
      split <;> rfl

private theorem decodedCode {ord : Option Nat} {tags : Bytes} {st after : State} {parts : List Bytes}
    (ok : SegmentOp.decode ord tags st = some (parts, after)) : after.code = st.code := by
  unfold SegmentOp.decode at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨⟨_, _⟩, _, last⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at last
  split at last <;> try contradiction
  cases last
  rfl

private theorem digestBound {ctx : VM.Context} {width : Nat} {xs out : Bytes}
    (ok : VM.hashN ctx width xs = some out) : out.length ≤ 520 := by
  simp only [VM.hashN, guard, beq_iff_eq] at ok
  split at ok <;> try contradiction
  cases ok
  rw [List.length_take]
  omega

theorem HashEffects.store (ctx : VM.Context) (ord : Option Nat) (b : UInt8)
    (args : Bytes) (width : Nat) (tags : Bytes) (st : State)
    (header : read byte args = some ((width,tags.length),tags)) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let (w, count) ← read ReleaseMachine.codeByte
        let parts ← ReleaseMachine.segmentList ord count
        let n := parts.flatten.length
        guard (n ≤ 1024)
        ReleaseMachine.debit (VM.blocks n + VM.units parts.length)
        let out ← liftM (VM.hashN ctx w parts.flatten)
        modify fun (s : State) => {s with hashCalls := s.hashCalls+1, hashBlocks := s.hashBlocks+VM.blocks n}
        ReleaseMachine.write (b.toNat % 16) out : ReleaseMachine.Op Unit) {st with code := args}
      guard u.code.isEmpty
      return u) = hashResult ctx ord b width tags st := by
  have decode : ReleaseMachine.segmentList ord tags.length {st with code := tags} =
      SegmentOp.decode ord tags st := by
    rw [← SegmentOp.decode.release, clean, List.append_nil]
  have lifted (v : Option Bytes) (s : State) :
      (liftM v : ReleaseMachine.Op Bytes) s = v.map (fun xs => (xs, s)) := by
    cases v <;> rfl
  simp only [hashResult, bind, StateT.bind, machineFields, header, Option.map_some,
    Option.bind_some, decode]
  cases ok : SegmentOp.decode ord tags st with
  | none => rfl
  | some pair =>
    obtain ⟨parts, after⟩ := pair
    have empty := (decodedCode ok).trans clean
    simp only [Option.bind_some, guard, ReleaseMachine.debit]
    by_cases fits : parts.flatten.length ≤ 1024
    · simp only [fits, ↓reduceIte, pure, StateT.pure, Option.bind_some]
      by_cases funded : VM.blocks parts.flatten.length + VM.units parts.length ≤ after.remaining
      · simp only [funded, ↓reduceIte, Option.bind_some, lifted]
        cases digest : VM.hashN ctx width parts.flatten with
        | none => rfl
        | some out =>
          let pay := {after with
            remaining := after.remaining-(VM.blocks parts.flatten.length + VM.units parts.length),
            hashCalls := after.hashCalls+1, hashBlocks := after.hashBlocks+VM.blocks parts.flatten.length}
          have same : {pay with code := []} = pay := by unfold pay; rw [← empty]
          have write := writeValue.store pay b out (digestBound digest)
          rw [same] at write
          exact write
      simp only [funded, ↓reduceIte]
      rfl
    simp only [fits, ↓reduceIte]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
