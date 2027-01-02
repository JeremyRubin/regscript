import WalkExecAllPathModel
import RegScript.Extensions.Instructions
import ExecSegmentModel
import RegScript.Base
import RegScript.Compute

/-! CHAIN reads its initial state and first counter before expanding
  the prefix selectors. The setup fee applies even with zero rounds.
  The final write sees every bank pop and the full activity receipt. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem chainFields {b : UInt8} {args rest : Bytes}
    (initial : BaseOperands b args rest) (family : b.toNat/16 = 14) :
    ∃ (f : HashOp.ChainFields) (tags : Bytes), args = f.wire ++ tags ∧
      f.count.toNat = tags.length := by
  have scanned : chainFrame (args++rest) = some (.op args rest) := by
    cases initial with
    | chain _ read => exact read
    | shared h _ => unfold sharedFamily at h; omega
    | _ => omega
  unfold chainFrame at scanned
  split at scanned
  · rename_i short
    have size := fixedWidth scanned
    match args with
    | seed::start::stop::packed::tags =>
      change Extensions.shortChain seed = true at short
      change (seed::start::stop::packed::tags).length = 4 + seed.toNat / 16 % 8 at size
      refine ⟨⟨seed,start,stop,packed,0⟩, tags, ?_, ?_⟩
      · simp [HashOp.ChainFields.wire, short]
      simp only [List.length_cons] at size
      simp only [HashOp.ChainFields.count, short, ↓reduceIte]
      have field : (seed / 16 % 8).toNat = seed.toNat / 16 % 8 := rfl
      omega
    | [] | [_] | [_,_] | [_,_,_] =>
      simp only [List.length_cons, List.length_nil] at size
      omega
  rename_i long
  cases read : (args++rest)[4]? with
  | none => simp [Wire.vector, read] at scanned
  | some n =>
    simp only [Wire.vector, read] at scanned
    have size := fixedWidth (n := 4+1+n.toNat) (tail := args++rest) scanned
    match args with
    | seed::start::stop::packed::count::tags =>
      have eq : count = n := Option.some.inj read
      change ¬ Extensions.shortChain seed = true at long
      refine ⟨⟨seed,start,stop,packed,count⟩, tags, ?_, ?_⟩
      · simp [HashOp.ChainFields.wire, long]
      simp [HashOp.ChainFields.count, long]
      simp only [List.length_cons, eq] at size ⊢
      omega
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] =>
      simp only [List.length_cons, List.length_nil] at size
      omega

def chainWrite (ctx : VM.Context) (b : UInt8) (seed : Bytes) (first stop width size : Nat)
    (parts : List Bytes) (after : State) : Option State :=
  let pre := parts.flatten.length
  let rounds := stop - first
  let cost := Compute.chain pre parts.length width size rounds
  if parts.length ≤ 62 ∧ pre + width + size ≤ 1024 ∧ seed.length = size ∧ first ≤ stop then
    if cost ≤ after.remaining then
      (VM.chainRounds ctx parts.flatten width size first rounds seed).bind fun out =>
        writeValue {after with
          remaining := after.remaining-cost,
          hashCalls := after.hashCalls+rounds,
          hashBlocks := after.hashBlocks + rounds * VM.blocks (pre+width+size)} b out
    else none
  else none

def chainStart (ord : Option Nat) (sel : UInt8) (st : State) : Option Bytes :=
  if 0x31 ≤ sel ∧ sel ≤ 0x3f then
    ord.bind fun i =>
      (SourceOp.value st.registers st.banks ord (sel - 0x31)).bind fun xs =>
        xs[i]?.map fun b => [b]
  else SourceOp.value st.registers st.banks ord sel

def chainResult (ctx : VM.Context) (ord : Option Nat) (b seed start stop packed : UInt8)
    (tags : Bytes) (st : State) : Option State :=
  (pathNode ord seed (1 + packed.toNat%32) st).bind fun (state, next) =>
    (chainStart ord start next).bind fun index =>
      if index.length ≤ 8 then
        (SegmentOp.decode ord tags next).bind fun (parts, after) =>
          chainWrite ctx b state (VM.unsigned index) stop.toNat
            (1 + packed.toNat/32) (1 + packed.toNat%32) parts after
      else none

private theorem startSource (ord : Option Nat) (sel : UInt8) (st : State) (rest : Bytes) :
    Extensions.chainStart ord sel {st with code := rest} =
      (chainStart ord sel st).map fun xs => (xs, {st with code := rest}) := by
  unfold Extensions.chainStart chainStart
  split
  · cases ord with
    | none => rfl
    | some i =>
      have lifted (s : State) :
          (liftM (some i) : ReleaseMachine.Op Nat) s = some (i, s) := rfl
      simp only [bind, StateT.bind, lifted, pure, Option.bind_some, SourceOp.value.release]
      cases SourceOp.value st.registers st.banks (some i) (sel - 0x31) with
      | none => rfl
      | some xs =>
        simp only [Option.map_some, Option.bind_some]
        cases xs[i]? <;> rfl
  exact SourceOp.value.release _ ord sel

private theorem seedSource (ord : Option Nat) (sel : UInt8) (size : Nat) (st : State) (rest : Bytes) :
    (if sel = 0xff then ReleaseMachine.takeStream size else ReleaseMachine.source ord sel)
        {st with code := rest} =
      (pathNode ord sel size st).map fun (xs, after) => (xs, {after with code := rest}) := by
  rw [nodeSource]
  unfold pathNode
  split
  · cases Wire.span size st.stream <;> rfl
  cases SourceOp.value st.registers st.banks ord sel <;> rfl

structure ChainEffects (ctx : VM.Context) (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (f : HashOp.ChainFields)
      (tags : Bytes) (st : State),
    b.toNat/16 = 14 → f.count.toNat = tags.length → st.code = [] →
    effects.ordinary ords pos b (f.wire ++ tags) st =
      if f.canonical then chainResult ctx ords.head? b f.seed f.digit f.stop f.widths tags st
      else none

/-- A successful round returns exactly the requested state size.
    The zero-round case retains the initial span. -/
theorem chainRounds_size {ctx : VM.Context} {pre seed out : Bytes} {width size first rounds : Nat}
    (fits : size ≤ 32) (initial : seed.length = size)
    (ok : VM.chainRounds ctx pre width size first rounds seed = some out) : out.length = size := by
  induction rounds generalizing first seed with
  | zero => cases ok; exact initial
  | succ rounds ih =>
    rw [VM.chainRounds] at ok
    obtain ⟨next, digest, done⟩ := Option.bind_eq_some_iff.mp ok
    apply ih _ done
    simp only [VM.hashN, guard, beq_iff_eq] at digest
    split at digest <;> try contradiction
    cases digest
    rw [List.length_take]
    omega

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

/-- The release round helper checks the counter range again. The byte
    endpoint and packed width establish those checks before invoking it. -/
theorem ChainEffects.store (ctx : VM.Context)
    (digest : List Bytes → Nat → Nat → Nat → Nat → Bytes → Option Bytes)
    (rounds : ∀ parts width size first stop seed,
      1 ≤ width ∧ width ≤ 8 ∧ first ≤ stop ∧ stop ≤ 255 →
      digest parts width size first stop seed =
        VM.chainRounds ctx parts.flatten width size first (stop-first) seed)
    (ord : Option Nat) (b seed start stop packed count : UInt8) (tags : Bytes) (st : State)
    (number : count.toNat = tags.length) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let stateSel ← ReleaseMachine.codeByte
        let startSel ← ReleaseMachine.codeByte
        let endAt ← ReleaseMachine.codeByte
        let field ← ReleaseMachine.codeByte
        let state ← if stateSel = 0xff then ReleaseMachine.takeStream (1 + field.toNat%32)
          else ReleaseMachine.source ord stateSel
        let index ← Extensions.chainStart ord startSel
        guard (index.length ≤ 8)
        let first := VM.unsigned index
        let parts ← ReleaseMachine.segments ord
        let pre := parts.flatten.length
        let width := 1 + field.toNat/32
        let size := 1 + field.toNat%32
        guard (parts.length ≤ 62 ∧ pre+width+size ≤ 1024 ∧ state.length = size ∧ first ≤ endAt.toNat)
        let n := endAt.toNat - first
        ReleaseMachine.debit (Compute.chain pre parts.length width size n)
        let out ← liftM (digest parts width size first endAt.toNat state)
        modify fun (s : State) => {s with
          hashCalls := s.hashCalls+n,
          hashBlocks := s.hashBlocks + n * VM.blocks (pre+width+size)}
        ReleaseMachine.write (b.toNat % 16) out : ReleaseMachine.Op Unit)
          {st with code := seed::start::stop::packed::count::tags}
      guard u.code.isEmpty
      return u) = chainResult ctx ord b seed start stop packed tags st := by
  have lifted (v : Option Bytes) (s : State) :
      (liftM v : ReleaseMachine.Op Bytes) s = v.map (fun xs => (xs, s)) := by
    cases v <;> rfl
  have byte (s : State) (b : UInt8) (tail : Bytes) :
      ReleaseMachine.codeByte {s with code := b::tail} = some (b, {s with code := tail}) := rfl
  simp only [chainResult, bind, pathBranch, StateT.bind, byte, Option.bind_some, pure, seedSource]
  cases selected : pathNode ord seed (1 + packed.toNat%32) st with
  | none => rfl
  | some pair =>
    obtain ⟨state, next⟩ := pair
    have empty := (nodeCode selected).trans clean
    have decode : ReleaseMachine.segments ord {next with code := count::tags} =
        SegmentOp.decode ord tags next := by
      change ReleaseMachine.segmentList ord count.toNat {next with code := tags} = _
      rw [number, ← SegmentOp.decode.release, empty, List.append_nil]
    simp only [Option.map_some, Option.bind_some, startSource]
    cases chainStart ord start next with
    | none => rfl
    | some index =>
      simp only [Option.map_some, Option.bind_some, guard]
      by_cases narrow : index.length ≤ 8
      · simp only [narrow, ↓reduceIte, StateT.pure, pure, Option.bind_some, decode]
        cases ok : SegmentOp.decode ord tags next with
        | none => rfl
        | some pair =>
          obtain ⟨parts, after⟩ := pair
          have empty := (decodedCode ok).trans empty
          simp only [Option.bind_some, chainWrite, ReleaseMachine.debit]
          generalize hw : 1 + packed.toNat/32 = width
          generalize hs : 1 + packed.toNat%32 = size
          generalize hf : VM.unsigned index = first
          generalize hn : stop.toNat - first = n
          generalize hc : Compute.chain parts.flatten.length parts.length width size n = cost
          have packedBound := packed.toNat_lt
          have stopBound := stop.toNat_lt
          by_cases valid : parts.length ≤ 62 ∧ parts.flatten.length + width + size ≤ 1024 ∧
              state.length = size ∧ first ≤ stop.toNat
          · simp only [if_pos valid, StateT.pure, pure, Option.bind_some]
            by_cases funded : cost ≤ after.remaining
            · have agree := rounds parts width size first stop.toNat state (by omega)
              rw [hn] at agree
              simp only [if_pos funded, Option.bind_some, lifted, agree]
              cases hash : VM.chainRounds ctx parts.flatten width size first n state with
              | none => rfl
              | some out =>
                let paid := {after with
                  remaining := after.remaining-cost,
                  hashCalls := after.hashCalls+n,
                  hashBlocks := after.hashBlocks + n * VM.blocks (parts.flatten.length+width+size)}
                have same : {paid with code := []} = paid := by unfold paid; rw [← empty]
                have write := writeValue.store paid b out
                  (by rw [chainRounds_size (by omega) valid.2.2.1 hash]; omega)
                rw [same] at write
                exact write
            simp only [if_neg funded]
            rfl
          simp only [if_neg valid]
          rfl
      simp only [narrow, ↓reduceIte]
      rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
