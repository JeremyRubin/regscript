import RegScript.Nano.Admission.Entry
import RegScript.Nano.Admission.Envelope
import RegScript.Nano.Admission.FlatMarker

namespace RegScript.NanoBase.EarlyReceipt
open CompiledEnvelope CompiledMerkle ShaMessage Std.Tactic.BVDecide

def shape (annex : Bool) (w : Sizes) : EntryProgram.Shape :=
  ⟨w 0,w 1,w 2,if annex then some (w 3) else none⟩

private def receipt (s : EntryProgram.Shape) (c last : ByteExpr) (ticks : BVExpr 32) (len : Nat) : BVExpr 65 :=
  if len < 2^32 then EntryProgram.result s c last (.const (BitVec.ofNat 32 len)) ticks (.const 0) else .const 0

private theorem receipt_eq (s : EntryProgram.Shape) (c last : ByteExpr) (ticks : BVExpr 32) (len : Nat)
    (a : BVExpr.Assignment) : (receipt s c last ticks len).eval a =
    EntryProgram.expected s (byte a c) (byte a last) len (ticks.eval a).toNat 0 := by
  unfold receipt
  split
  · rename_i fits
    rw [EntryProgram.result_eq]
    simp [Nat.mod_eq_of_lt fits,byte]
  · rename_i huge
    have smaller := Nat.min_le_left 4000000 (16*s.physical)
    have tooBig : ¬len ≤ EntryProgram.limit s := by unfold EntryProgram.limit; omega
    simp [EntryProgram.expected,tooBig]

private def arm (s : EntryProgram.Shape) (c last : ByteExpr) (ticks : BVExpr 32) (prog : List ByteExpr) : BVExpr 66 :=
  HeaderFacts.select (band (HeaderFacts.pins prog).accepted (FlatMarker.check prog))
    (.append (.const 1#1) (receipt s c last ticks prog.length) rfl) (.const 0)

/-- Pin 65 marks applicability. A matched but unfunded spend returns
its zero receipt with pin 65 set. -/
def read (v : BitVec 66) : Option (BitVec 65) :=
  if v.getLsbD 65 then some (v.extractLsb' 0 65) else none

def response (s : EntryProgram.Shape) (c last : UInt8) (ticks : Nat) (prog : Bytes) :=
  if FlatMarker.accepts prog then some (EntryProgram.expected s c last prog.length ticks 0) else none

private theorem arm_eq (s : EntryProgram.Shape) (c last : ByteExpr) (ticks : BVExpr 32) (prog : List ByteExpr)
    (a : BVExpr.Assignment) :
    read ((arm s c last ticks prog).eval a) =
      (Compute.readHeader ((prog.map (byte a)).map UInt8.toFin)).bind fun _ =>
        response s (byte a c) (byte a last) (ticks.eval a).toNat (prog.map (byte a)) := by
  have one (v : BitVec 65) : read (1#1 ++ v) = some v := by
    unfold read
    rw [BitVec.getLsbD_append,BitVec.extractLsb'_append_eq_right]; rfl
  have zero : read 0 = none := rfl
  simp only [arm,HeaderFacts.select_eq,band_eq,FlatMarker.check_eq,HeaderFacts.valid_eq,
    BVExpr.eval_append,BVExpr.eval_const]
  simp only [List.map_map,Function.comp_def]
  cases h : Compute.readHeader (prog.map fun x => (byte a x).toFin) <;>
    cases m : FlatMarker.accepts (prog.map (byte a)) <;>
    simp only [Option.isSome_none,Option.isSome_some,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,
      if_true,zero,Option.bind_none,Option.bind_some,one,response,m,List.length_map,receipt_eq]

def expression (annex : Bool) (w : Sizes) (f : Fields ByteExpr) (ticks : BVExpr 32) : BVExpr 66 :=
  let c := (f 2).headD (literal 0)
  let last := (f 3).headD (literal 0)
  let tag := (Candidate.receipt (f 1) ((f 2).drop 1) (f 4) (f 5)
    ((f 6).headD (literal 0))).headD (literal 0)
  let choose := HeaderFacts.select (same tag (literal 1)) (arm (shape annex w) c last ticks (f 1))
    (HeaderFacts.select (same tag (literal 2)) (arm (shape annex w) c last ticks (f 5)) (.const 0))
  HeaderFacts.select (gate annex w f) choose (.const 0)

theorem expression_eq (annex : Bool) (vs : Fields UInt8) (ticks : BVExpr 32) :
    let w := fun i => (vs i).length
    let a := assignment (InputFields.bytes vs)
    read ((expression annex w (InputFields.field w) ticks).eval a) =
      (spec annex w vs).bind fun e =>
        response (shape annex w) ((vs 2).headD 0) ((vs 3).headD 0) (ticks.eval a).toNat e.program := by
  let w := fun i => (vs i).length
  let a := assignment (InputFields.bytes vs)
  let f := InputFields.field w
  have val (i : Fin 7) : (f i).map (byte a) = vs i := InputFields.field_eq vs i
  have head (i : Fin 7) : byte a ((f i).headD (literal 0)) = (vs i).headD 0 := by
    rw [← List.headD_map (f := byte a),val]; rfl
  have tag := Candidate.tag_value a (f 1) ((f 2).drop 1) (f 4) (f 5) ((f 6).headD (literal 0))
  rw [List.map_drop,val,val,val,val,head] at tag
  have outer := gate_eq a annex w f
  rw [val,val] at outer
  let answer := response (shape annex w) ((vs 2).headD 0) ((vs 3).headD 0) (ticks.eval a).toNat
  have inner (i : Fin 7) : read ((arm (shape annex w) ((f 2).headD (literal 0)) ((f 3).headD (literal 0))
      ticks (f i)).eval a) = (Compute.readHeader ((vs i).map UInt8.toFin)).bind fun _ => answer (vs i) := by
    rw [arm_eq,head,head,val]
  change read ((expression annex w f ticks).eval a) = (spec annex w vs).bind (fun e => answer e.program)
  simp only [expression,HeaderFacts.select_eq,outer,same_eq,tag]
  have lit (b : UInt8) : byte a (literal b) = b := rfl
  simp only [lit]
  unfold spec Candidate.spec
  have zero : read 0 = none := rfl
  cases g : framing annex w (vs 2) (vs 3) <;>
    cases r : committed (vs 1) ((vs 2).drop 1) (vs 4) <;>
    by_cases dec : (vs 6).headD 0=1 <;>
    cases ex : committed (vs 5) ((vs 2).drop 1) (vs 4) <;>
    simp only [dec,ex,Bool.false_eq_true,and_true,and_false,guard,bind,
      pure,failure,Option.bind_some,Option.bind_none,BVExpr.eval_const,zero,↓reduceIte,
      show ((1 : UInt8)==1) = true by decide, show ((2 : UInt8)==1) = false by decide,
      show ((2 : UInt8)==2) = true by decide, show ((0 : UInt8)==1) = false by decide,
      show ((0 : UInt8)==2) = false by decide,inner,Option.bind_assoc]

private def lanes (vs : Fields UInt8) (ticks : UInt32) : Fields UInt8 := fun i =>
  if i = 6 then [(vs 6).headD 0,⟨ticks.toBitVec.extractLsb' 0 8⟩,⟨ticks.toBitVec.extractLsb' 8 8⟩,
    ⟨ticks.toBitVec.extractLsb' 16 8⟩,⟨ticks.toBitVec.extractLsb' 24 8⟩] else vs i

private def tickWord (f : Fields ByteExpr) : BVExpr 32 :=
  let lane := fun i => (f 6)[i]?.getD (literal 0)
  .append (lane 4) (.append (lane 3) (.append (lane 2) (lane 1) rfl) rfl) rfl

private theorem tick_eq (vs : Fields UInt8) (ticks : UInt32) :
    let v := lanes vs ticks
    let f := InputFields.field fun i => (v i).length
    (tickWord f).eval (assignment (InputFields.bytes v)) = ticks.toBitVec := by
  let v := lanes vs ticks
  let f := InputFields.field fun i => (v i).length
  let a := assignment (InputFields.bytes v)
  have mapped : (f 6).map (byte a) = v 6 := InputFields.field_eq v 6
  have lane (i : Nat) : ((f 6)[i]?.getD (literal 0)).eval a = ((v 6)[i]?.getD 0).toBitVec := by
    rw [← mapped,List.getElem?_map]
    cases q : (f 6)[i]? <;> rfl
  change (tickWord f).eval a = _
  simp only [tickWord,BVExpr.eval_append,lane]
  have slices (x : BitVec 32) : (x.extractLsb' 24 8 ++ (x.extractLsb' 16 8 ++
    (x.extractLsb' 8 8 ++ x.extractLsb' 0 8))) = x := by bv_normalize
  exact slices ticks.toBitVec

def program (annex : Bool) (w : Sizes) :=
  let f := InputFields.field w
  Circuit.wordProgram (expression annex w f (tickWord f))

def evaluate (annex : Bool) (vs : Fields UInt8) (ticks : UInt32) :=
  let input := lanes vs ticks
  let p := program annex fun i => (input i).length
  read (p.compute (assignment (InputFields.bytes input)))

theorem evaluate_eq (annex : Bool) (vs : Fields UInt8) (ticks : UInt32) :
    let w := fun i => (vs i).length
    evaluate annex vs ticks = (spec annex w vs).bind fun e =>
      response (shape annex w) ((vs 2).headD 0) ((vs 3).headD 0) ticks.toNat e.program := by
  unfold evaluate program
  dsimp only
  rw [Circuit.compute_eq,expression_eq,tick_eq]
  rfl

theorem program_eq (annex : Bool) (vs : Fields UInt8) (ticks : UInt32) :
    let v := lanes vs ticks
    let p := program annex fun i => (v i).length
    (run p.body (p.input (assignment (InputFields.bytes v)))).map (read ∘ p.read) =
      some ((spec annex (fun i => (vs i).length) vs).bind fun e =>
        response (shape annex (fun i => (vs i).length)) ((vs 2).headD 0) ((vs 3).headD 0) ticks.toNat e.program) := by
  let v := lanes vs ticks
  let w := fun i => (v i).length
  let p := program annex w
  let f := InputFields.field w
  let a := assignment (InputFields.bytes v)
  have h := Circuit.wordProgram_eq (expression annex w f (tickWord f)) a
  change (run p.body (p.input a)).map p.read = _ at h
  change (run p.body (p.input a)).map (read ∘ p.read) = _
  rw [← Option.map_map,h,Option.map_some,expression_eq,tick_eq]; rfl

end RegScript.NanoBase.EarlyReceipt
