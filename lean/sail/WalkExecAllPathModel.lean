import WalkExecAllPairModel
import ExecHashEncoding
import WalkExecAllOrdinaryFields
import RegScript.Base
import RegScript.Compute

/-! PATH resolves both address operands before the optional stream
  node. It then consumes all siblings in one read. A successful
  traversal records the parent levels and the optional leaf separately. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem pathFields {b : UInt8} {args rest : Bytes}
    (initial : BaseOperands b args rest) (family : b.toNat/16 = 7) :
    ∃ f : HashOp.PathFields, args = f.wire := by
  have size : args.length = pathWidth (args++rest) := by
    cases initial with
    | path _ width => exact width
    | shared h _ => unfold sharedFamily at h; omega
    | _ => omega
  unfold pathWidth at size
  split at size
  · rename_i short
    match args with
    | [a,b,c,d] =>
      refine ⟨⟨a,b,c,d,0⟩, ?_⟩
      change 128 ≤ a at short
      simp [HashOp.PathFields.wire, short]
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ =>
      simp [List.length_cons] at size
  rename_i long
  match args with
  | [a,b,c,d,e] =>
    refine ⟨⟨a,b,c,d,e⟩, ?_⟩
    change ¬ 128 ≤ a at long
    simp [HashOp.PathFields.wire, long]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ =>
    simp [List.length_cons] at size

def pathNode (ord : Option Nat) (sel : UInt8) (size : Nat) (st : State) : Option (Bytes × State) :=
  if sel = 0xff then
    (Wire.span size st.stream).map fun (node, tail) => (node, {st with stream := tail})
  else (SourceOp.value st.registers st.banks ord sel).map fun node => (node, st)

def pathLeaf (ctx : VM.Context) (pre : Bytes) (width size index leaf : Nat) (node : Bytes) :=
  if leaf = 0 then some node
  else VM.hashN ctx size [pre,VM.bigEndian 0 width,VM.bigEndian index width,node].flatten

def pathOutput (ctx : VM.Context) (b : UInt8) (pre : Bytes) (width size index depth leaf : Nat)
    (node siblings : Bytes) (st : State) : Option State :=
  let total := pre.length + 2*width + 2*size
  (pathLeaf ctx pre width size index leaf node).bind fun initial =>
    (VM.pathLevels ctx pre width size 0 index depth initial {stream := siblings}).bind fun (root, _) =>
      writeValue {st with
        hashCalls := st.hashCalls + (depth+leaf)
        hashBlocks := st.hashBlocks + (depth * VM.blocks total + leaf * VM.blocks (total-size))} b root

def pathCharge (ctx : VM.Context) (b : UInt8) (pre : Bytes) (width size index depth leaf : Nat)
    (node siblings : Bytes) (st : State) : Option State :=
  let total := pre.length + 2*width + 2*size
  let cost := Compute.path total depth leaf
  if total ≤ 1024 then
    if cost ≤ st.remaining then
      pathOutput ctx b pre width size index depth leaf node siblings
        {st with remaining := st.remaining-cost}
    else none
  else none

def pathResult (ctx : VM.Context) (ord : Option Nat) (b preSel indexSel mode packed sel : UInt8)
    (st : State) : Option State :=
  (SourceOp.value st.registers st.banks ord preSel).bind fun pre =>
    (SourceOp.value st.registers st.banks ord indexSel).bind fun encoded =>
      let index := VM.unsigned encoded
      let width := 1 + packed.toNat/32
      let size := 1 + packed.toNat%32
      let depth := mode.toNat%128
      let leaf := mode.toNat/128
      if encoded.length ≤ 8 then
        if index < 256^width then
          (pathNode ord sel size st).bind fun (node, after) =>
            if node.length = size then
              (Wire.span (depth*size) after.stream).bind fun (siblings, tail) =>
                pathCharge ctx b pre width size index depth leaf node siblings
                  {after with stream := tail}
            else none
        else none
      else none

structure PathEffects (ctx : VM.Context) (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (f : HashOp.PathFields) (st : State),
    b.toNat/16 = 7 → st.code = [] →
    effects.ordinary ords pos b f.wire st =
      if f.canonical then pathResult ctx ords.head? b f.pre f.index f.mode f.widths f.node st
      else none

private theorem pathHashSize {ctx : VM.Context} {input out : Bytes} {size : Nat}
    (fits : size ≤ 32) (ok : VM.hashN ctx size input = some out) : out.length = size := by
  simp only [VM.hashN, guard, beq_iff_eq] at ok
  split at ok <;> try contradiction
  cases ok
  rw [List.length_take]
  omega

theorem pathLeaf_size {ctx : VM.Context} {pre node out : Bytes} {width size index leaf : Nat}
    (fits : size ≤ 32) (initial : node.length = size)
    (ok : pathLeaf ctx pre width size index leaf node = some out) : out.length = size := by
  unfold pathLeaf at ok
  split at ok
  · cases ok; exact initial
  exact pathHashSize fits ok

theorem pathLevels_size {ctx : VM.Context} {pre node root : Bytes} {width size level index depth : Nat}
    {st final : VM.Machine} (fits : size ≤ 32) (initial : node.length = size)
    (ok : VM.pathLevels ctx pre width size level index depth node st = some (root, final)) :
    root.length = size := by
  induction depth generalizing node level index st with
  | zero => cases ok; exact initial
  | succ depth ih =>
    rw [VM.pathLevels] at ok
    obtain ⟨⟨sibling, next⟩, _, cont⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, hash, after⟩ := Option.bind_eq_some_iff.mp cont
    exact ih (pathHashSize fits hash) after

theorem pathBranch {α β : Type} (condition : Prop) [Decidable condition]
    (x y : ReleaseMachine.Op α) (f : α → ReleaseMachine.Op β) :
    (if condition then StateT.bind x f else StateT.bind y f) =
      StateT.bind (if condition then x else y) f := by
  split <;> rfl

theorem nodeSource (ord : Option Nat) (sel : UInt8) (size : Nat) (st : State) :
    (if sel = 0xff then ReleaseMachine.takeStream size else ReleaseMachine.source ord sel) st =
      pathNode ord sel size st := by
  unfold pathNode
  split
  · simp only [ReleaseMachine.takeStream]
    cases Wire.span size st.stream <;> rfl
  exact SourceOp.value.release st ord sel

theorem nodeCode {ord : Option Nat} {sel : UInt8} {size : Nat} {st after : State}
    {node : Bytes} (ok : pathNode ord sel size st = some (node, after)) : after.code = st.code := by
  unfold pathNode at ok
  split at ok
  · obtain ⟨⟨_, _⟩, _, h⟩ := Option.map_eq_some_iff.mp ok
    cases h
    rfl
  obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp ok
  cases h
  rfl

private theorem readLeaf (ctx : VM.Context) (pre : Bytes) (width size index leaf : Nat)
    (node : Bytes) (s : State) :
    ((if leaf = 0 then StateT.pure node else
      liftM (VM.hashN ctx size [pre,VM.bigEndian 0 width,VM.bigEndian index width,node].flatten)) :
        ReleaseMachine.Op Bytes) s =
      (pathLeaf ctx pre width size index leaf node).map (fun v => (v,s)) := by
  unfold pathLeaf
  split
  · rfl
  cases VM.hashN ctx size [pre,VM.bigEndian 0 width,VM.bigEndian index width,node].flatten <;> rfl

theorem PathEffects.store (ctx : VM.Context)
    (digest : Bytes → Nat → Nat → Nat → Nat → Bytes → Bytes → Option Bytes)
    (levels : ∀ pre width size index depth node siblings,
      1 ≤ width ∧ width ≤ 8 ∧ size ≤ 520 ∧ index < 256^width ∧ depth ≤ 127 ∧
        siblings.length = depth*size →
      digest pre width size index depth node siblings =
        (VM.pathLevels ctx pre width size 0 index depth node {stream := siblings}).map Prod.fst)
    (ord : Option Nat) (b preSel indexSel mode packed sel : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let pre ← ReleaseWords.operand (ReleaseMachine.effects ord)
        let encoded ← ReleaseWords.operand (ReleaseMachine.effects ord)
        guard (encoded.length ≤ 8)
        let index := VM.unsigned encoded
        let flags ← ReleaseMachine.codeByte
        let field ← ReleaseMachine.codeByte
        let selector ← ReleaseMachine.codeByte
        let width := 1 + field.toNat/32
        let size := 1 + field.toNat%32
        let depth := flags.toNat%128
        let leaf := flags.toNat/128
        guard (index < 256^width)
        let node ← if selector = 0xff then ReleaseMachine.takeStream size
          else ReleaseMachine.source ord selector
        guard (node.length = size)
        let siblings ← ReleaseMachine.takeStream (depth*size)
        let total := pre.length + 2*width + 2*size
        guard (total ≤ 1024)
        ReleaseMachine.debit (Compute.path total depth leaf)
        let initial ← if leaf = 0 then pure node else
          liftM (VM.hashN ctx size [pre,VM.bigEndian 0 width,VM.bigEndian index width,node].flatten)
        let root ← liftM (digest pre width size index depth initial siblings)
        modify fun (s : State) => {s with
          hashCalls := s.hashCalls + (depth+leaf)
          hashBlocks := s.hashBlocks + (depth * VM.blocks total + leaf * VM.blocks (total-size))}
        ReleaseMachine.write (b.toNat % 16) root : ReleaseMachine.Op Unit)
          {st with code := [preSel,indexSel,mode,packed,sel]}
      guard u.code.isEmpty
      return u) = pathResult ctx ord b preSel indexSel mode packed sel st := by
  have lifted (v : Option Bytes) (s : State) :
      (liftM v : ReleaseMachine.Op Bytes) s = v.map (fun xs => (xs, s)) := by
    cases v <;> rfl
  simp only [pathResult, bind, pathBranch, StateT.bind, readSelector]
  cases SourceOp.value st.registers st.banks ord preSel with
  | none => rfl
  | some pre =>
    simp only [Option.map_some, Option.bind_some, readSelector]
    cases SourceOp.value st.registers st.banks ord indexSel with
    | none => rfl
    | some encoded =>
      simp only [Option.map_some, Option.bind_some, guard]
      by_cases short : encoded.length ≤ 8
      case neg => simp only [if_neg short]; rfl
      simp only [if_pos short, pure, StateT.pure, Option.bind_some, ReleaseMachine.codeByte]
      generalize hw : 1 + packed.toNat/32 = width
      generalize hs : 1 + packed.toNat%32 = size
      generalize hi : VM.unsigned encoded = index
      generalize hd : mode.toNat%128 = depth
      generalize hf : mode.toNat/128 = leaf
      have := packed.toNat_lt
      have fits : size ≤ 32 := by omega
      by_cases valid : index < 256^width
      case neg => simp only [if_neg valid]; rfl
      simp only [if_pos valid, StateT.pure, pure, Option.bind_some, nodeSource,
        show ({st with code := []} : State) = st by rw [← clean]]
      cases read : pathNode ord sel size st with
      | none => rfl
      | some entry =>
        obtain ⟨node, after⟩ := entry
        have empty := (nodeCode read).trans clean
        simp only [Option.bind_some]
        by_cases correct : node.length = size
        case neg => simp only [if_neg correct]; rfl
        simp only [if_pos correct, StateT.pure, pure, Option.bind_some, ReleaseMachine.takeStream, bind]
        cases fields : Wire.span (depth*size) after.stream with
        | none => rfl
        | some pair =>
          obtain ⟨siblings, tail⟩ := pair
          have length : siblings.length = depth*size := by
            dsimp only [Wire.span] at fields
            split at fields <;> try contradiction
            cases fields
            assumption
          simp only [Option.bind_some, pathCharge, ReleaseMachine.debit]
          generalize hn : pre.length + 2*width + 2*size = total
          generalize hc : Compute.path total depth leaf = cost
          by_cases bounded : total ≤ 1024
          case neg => simp only [if_neg bounded]; rfl
          simp only [if_pos bounded, StateT.pure, pure, Option.bind_some]
          by_cases funded : cost ≤ after.remaining
          case neg => simp only [if_neg funded]; rfl
          simp only [if_pos funded, Option.bind_some, pathOutput, hn, readLeaf]
          cases leafOk : pathLeaf ctx pre width size index leaf node with
          | none => rfl
          | some initial =>
            have agree := levels pre width size index depth initial siblings (by omega)
            simp only [Option.map_some, Option.bind_some, agree, lifted]
            cases ok : VM.pathLevels ctx pre width size 0 index depth initial {stream := siblings} with
            | none => rfl
            | some pair =>
              obtain ⟨root, final⟩ := pair
              have out := pathLevels_size fits (pathLeaf_size fits correct leafOk) ok
              let paid := {after with
                stream := tail, remaining := after.remaining-cost
                hashCalls := after.hashCalls + (depth+leaf)
                hashBlocks := after.hashBlocks + (depth * VM.blocks total + leaf * VM.blocks (total-size))}
              have same : {paid with code := []} = paid := by unfold paid; rw [← empty]
              have write := writeValue.store paid b root (by omega)
              rw [same] at write
              exact write

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
