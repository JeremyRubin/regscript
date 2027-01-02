import WalkExecAllShaResolve
import WalkExecAllJoinModel
import ExecStreamFee
import ExecStreamResult

/-! The linked code checks the saved state's size before reading the
  selectors, then validates its contents after charging. All failed
  paths reject. A successful write observes both group pops and the
  charge for the expanded vector and actual compression blocks. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def streamCharged (f : Fields) (raw : Bytes) (parts : List Bytes) (after : State) : State :=
  {after with
    remaining := after.remaining - streamCost f raw parts
    hashCalls := after.hashCalls + 1
    hashBlocks := after.hashBlocks + streamBlocks f raw parts}

def streamResult (ord : Option Nat) (b : UInt8) (f : Fields) (tags : Bytes) (st : State) :
    Option State := do
  let raw ← streamSource st ord f
  let (parts, after) ← SegmentOp.decode ord tags st
  guard (parts.all fun x => x.length ≤ 520)
  guard (streamCost f raw parts ≤ after.remaining)
  let out ← Sha.result raw parts (streamFinal f) f.framed
  writeValue (streamCharged f raw parts after) b (streamOutput f out)

private theorem selectedStream {b : UInt8} (family : b.toNat / 16 = 1) (args : Bytes) :
    Extensions.opcode b args = some .stream := by
  have eq : Extensions.opcode b [] = some .stream :=
    (show ∀ i : Fin 256, i.val / 16 = 1 → Extensions.opcode (UInt8.ofFin i) [] = some .stream by
      decide +kernel) b.toFin family
  rw [← eq]
  unfold Extensions.opcode
  simp only [family, show ¬(1:Nat) = 11 by decide, show ¬(1:Nat) = 13 by decide, ↓reduceIte]

private theorem stateRead (st : State) (ord : Option Nat) (f : Fields) (tags : Bytes)
    (next : Extensions.StreamingSha.State → ReleaseMachine.Op Unit) :
    (if f.state = 32 then StateT.bind (StateT.pure initial) next else
      StateT.bind (ReleaseMachine.source ord f.state) fun xs =>
        StateT.bind (StateT.lift (Extensions.StreamingSha.decode xs)) next)
        {st with code := tags} =
    ((streamSource st ord f).bind Extensions.StreamingSha.decode).bind
      fun s => next s {st with code := tags} := by
  by_cases implicitIV : f.state = 32
  · simp only [implicitIV, streamSource, ↓reduceIte, Option.bind_some,
      decode_encode initial (by decide)]
    rfl
  simp only [streamSource, implicitIV, ↓reduceIte, bind, StateT.bind, SourceOp.value.release]
  cases selected : SourceOp.value st.registers st.banks ord f.state with
  | none => rfl
  | some raw =>
    simp only [Option.map_some, Option.bind_some]
    split
    · rw [Option.bind_some]
      cases Extensions.StreamingSha.decode raw <;> rfl
    rename_i invalid
    have absent : Extensions.StreamingSha.decode raw = none := by
      simp [Extensions.StreamingSha.decode, guard, invalid, failure]
    rw [absent]
    rfl

theorem streamModel (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (ords : List Nat)
    (pos : Nat) (b : UInt8) (header tags : Bytes) (st : State) (f : Fields)
    (family : b.toNat/16 = 1) (wire : Encoding header f)
    (read : readFields (header++tags) = some f) (count : tags.length = f.count) (clean : st.code = []) :
    (Extensions.services ctx host).ordinary ords pos b (header++tags) st =
      streamResult ords.head? b f tags st := by
  have decode : ReleaseMachine.segmentList ords.head? f.count {st with code := tags} =
      SegmentOp.decode ords.head? tags st := by
    rw [← count, ← SegmentOp.decode.release, clean, List.append_nil]
  have field := Wire.span_append header tags _ wire.bounds.1
  have initialState (s : State) : (MonadState.get : ReleaseMachine.Op State) s = some (s,s) := rfl
  delta Extensions.services
  simp only [selectedStream family,
    show ∀ xs, Extensions.Opcode.stream.operands xs = some xs from fun _ => rfl,
    ReleaseMachine.framed, StateT.run,
    Extensions.Opcode.perform, stream, readParts, streamResult, bind, StateT.bind, pure,
    Option.bind_some, initialState, read, liftM, monadLift, MonadLift.monadLift, StateT.lift,
    ReleaseMachine.takeCode, field]
  rw [stateRead st ords.head? f tags]
  cases source : streamSource st ords.head? f with
  | none => rfl
  | some raw =>
    simp only [Option.bind_some, StateT.bind, decode, Sha.result, bind]
    cases ok : SegmentOp.decode ords.head? tags st with
    | none => cases Extensions.StreamingSha.decode raw <;> rfl
    | some pair =>
      obtain ⟨parts, after⟩ := pair
      have empty := decodedClean clean ok
      by_cases bounded : parts.all (fun x => decide (x.length ≤ 520)) = true
      case neg =>
        simp only [Option.bind_some, bounded, guard]
        cases Extensions.StreamingSha.decode raw <;> rfl
      simp only [Option.bind_some, bounded, guard, ↓reduceIte, StateT.pure, pure,
        ← List.length_flatten, ReleaseMachine.debit]
      cases valid : Extensions.StreamingSha.decode raw with
      | none =>
        by_cases enough : streamCost f raw parts ≤ after.remaining <;>
          simp only [enough, ↓reduceIte] <;> rfl
      | some s =>
        let input := if f.framed then frameParts parts else parts
        have num : (if f.framed then frameParts parts else parts).length = parts.length := by
          split <;> simp [frameParts]
        have blockCount : blocks f.mode
            (s.pending.length + (if f.framed then frameParts parts else parts).flatten.length) =
            streamBlocks f raw parts := by
          rw [(Sha.decoded valid).2, streamBlocks]
          split
          · rw [frameParts_length]
            congr 1; omega
          rfl
        have mode : (if streamFinal f then Mode.finalize else .update) = f.mode := by
          unfold streamFinal
          cases f.mode <;> rfl
        have cost : VM.units parts.length + streamBlocks f raw parts = streamCost f raw parts := rfl
        simp only [Option.bind_some, num, blockCount, cost, mode]
        by_cases size : s.count + input.flatten.length < 2^61
        case neg =>
          unfold input at size
          simp only [size, ↓reduceIte]
          by_cases enough : streamCost f raw parts ≤ after.remaining <;>
            simp only [enough, ↓reduceIte] <;> rfl
        unfold input at size
        simp only [size, ↓reduceIte, StateT.pure, pure, Option.bind_some]
        by_cases enough : streamCost f raw parts ≤ after.remaining
        case neg => simp only [enough, ↓reduceIte]; rfl
        simp only [enough, ↓reduceIte, Option.bind_some]
        have ok : Sha.result raw parts (streamFinal f) f.framed = some (result f.mode s input) := by
          simp only [input, Sha.result, valid, mode, guard, size, bind, pure, ↓reduceIte, Option.bind_some]
        have fits : (streamOutput f (result f.mode s input)).length ≤ 520 := by
          have := Sha.result_size ok
          unfold streamOutput
          split at this
          · rename_i final
            rw [if_pos final, List.length_take]; omega
          rename_i update
          rw [if_neg update]; omega
        let pay := streamCharged f raw parts after
        have same : {pay with code := []} = pay := by unfold pay streamCharged; rw [← empty]
        have write := writeValue.store pay b _ fits
        rw [same] at write
        cases branch : f.mode <;>
          simp only [streamOutput, streamFinal, branch] at write ⊢ <;> exact write


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
