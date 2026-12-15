import RegScript.NanoCandidate
import RegScript.NanoHeaderFacts
import RegScript.ReleaseHost

namespace RegScript.NanoBase.CompiledEnvelope
open Std.Tactic.BVDecide ShaMessage CompiledMerkle

/-- Stream, raw presentation, complete control, annex, spent output
script, expanded program, and decoder-success byte, in that order. -/
abbrev Fields (α : Type) := Fin 7 → List α
abbrev Sizes := Fin 7 → Nat

private def lengths (annex : Bool) (w : Sizes) :=
  [w 0,w 1,w 2] ++ (if annex then [w 3] else [])

def physical (annex : Bool) (w : Sizes) :=
  let sizes := lengths annex w
  (Host.compact sizes.length).length + (sizes.map fun n => (Host.compact n).length+n).sum

private def fits (annex : Bool) (w : Sizes) : Bool :=
  let path := w 2 - 1
  path%32 == 0 && path ≤ 4096 && w 1 ≤ physical annex w && physical annex w ≤ Compute.blockLimit

private def byteTag (xs : List ByteExpr) (v : UInt8) := same (xs.headD (literal 0)) (literal v)

private theorem tag_eq (a : BVExpr.Assignment) (xs : List ByteExpr) (v : UInt8) :
    flag a (byteTag xs v) = ((xs.map (byte a)).headD 0 == v) := by
  simp only [byteTag, same_eq, ← List.headD_map (f := byte a)]
  rfl

private def gate (annex : Bool) (w : Sizes) (f : Fields ByteExpr) : Bit :=
  if fits annex w then band (byteTag (f 2) 0xdb) (if annex then byteTag (f 3) 0x50 else .const 1)
  else .const 0

private def framing (annex : Bool) (w : Sizes) (control last : Bytes) : Bool :=
  fits annex w && (control.headD 0 == 0xdb) && (!annex || (last.headD 0 == 0x50))

private theorem gate_eq (a : BVExpr.Assignment) (annex : Bool) (w : Sizes) (f : Fields ByteExpr) :
    flag a (gate annex w f) = framing annex w ((f 2).map (byte a)) ((f 3).map (byte a)) := by
  unfold gate
  split <;> rename_i h
  · cases annex <;> simp only [framing, h, Bool.true_and, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.not_true, Bool.false_or, if_true, if_false, Bool.false_eq_true, band_eq, tag_eq]
    simp [flag]
  · simp [framing, h, flag]

private def candidate (f : Fields ByteExpr) :=
  Candidate.receipt (f 1) ((f 2).drop 1) (f 4) (f 5) ((f 6).headD (literal 0))

def payload (f : Fields ByteExpr) := f 0 ++ f 3 ++ candidate f

private def header (f : Fields ByteExpr) (c : List ByteExpr) :=
  HeaderFacts.select (byteTag c 1) (HeaderFacts.expression (f 1)) (HeaderFacts.expression (f 5))

def output (annex : Bool) (w : Sizes) (f : Fields ByteExpr) :
    BVExpr (1+(37+8*(payload f).length)) :=
  let c := candidate f
  .append (gate annex w f) (.append (header f c) (ByteOutput.pack (f 0 ++ f 3 ++ c)) rfl) rfl

private def assemble (annex : Bool) (w : Sizes) (ok : Bool) (info : Option Compute.Header) (data : Bytes) :
    Option ReleaseHost.Envelope := do
  guard ok
  let hdr ← info
  let stream := data.take (w 0)
  let tail := data.drop (w 0)
  let last := tail.take (w 3)
  let c ← Candidate.read (w 1) (w 5) (tail.drop (w 3))
  return ⟨c.program,stream,c.leafHash,if annex then some last else none,physical annex w,hdr.declared⟩

def read (annex : Bool) (w : Sizes) (bytes : Nat) (v : BitVec (1+(37+8*bytes))) :=
  assemble annex w (v.getLsbD (37+8*bytes)) (HeaderFacts.decode (v.extractLsb' (8*bytes) 37))
    (ByteOutput.read bytes (v.extractLsb' 0 (8*bytes)))

private theorem controls (ok : BitVec 1) (h : BitVec 37) (b : BitVec n) :
    (ok ++ (h ++ b)).getLsbD (37+n) = ok.getLsbD 0 ∧
    (ok ++ (h ++ b)).extractLsb' n 37 = h ∧
    (ok ++ (h ++ b)).extractLsb' 0 n = b := by
  constructor
  · rw [BitVec.getLsbD_append]; simp
  constructor
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_left]
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_right]

theorem program_span (annex : Bool) (w : Sizes) (n : Nat) (v : BitVec (1+(37+8*n))) (e : ReleaseHost.Envelope)
    (ok : read annex w n v = some e) :
    ∃ len, e.program = ((ByteOutput.read n (v.extractLsb' 0 (8*n))).drop (w 0+w 3+33)).take len := by
  let data := ByteOutput.read n (v.extractLsb' 0 (8*n))
  let rest := (data.drop (w 0)).drop (w 3)
  unfold read assemble at ok
  cases hb : v.getLsbD (37+8*n) <;> simp only [hb, guard, Bool.false_eq_true, if_false, if_true,
    bind, failure, Option.bind_none] at ok
  · contradiction
  cases hh : HeaderFacts.decode (v.extractLsb' (8*n) 37) <;> simp only [hh, Option.bind_some, Option.bind_none] at ok
  · contradiction
  cases hc : Candidate.read (w 1) (w 5) rest with
  | none =>
    change Option.bind (Candidate.read (w 1) (w 5) rest) _ = _ at ok
    simp [hc] at ok
  | some c =>
    change Option.bind (Candidate.read (w 1) (w 5) rest) _ = _ at ok
    rw [hc, Option.bind_some] at ok
    cases ok
    obtain ⟨len,h⟩ := Candidate.program_span (w 1) (w 5) rest c hc
    refine ⟨len,?_⟩
    simpa [rest, data, List.drop_drop, Nat.add_assoc] using h

def spec (annex : Bool) (w : Sizes) (vs : Fields UInt8) : Option ReleaseHost.Envelope := do
  guard (framing annex w (vs 2) (vs 3))
  let c ← Candidate.spec (vs 1) ((vs 2).drop 1) (vs 4) (if (vs 6).headD 0 = 1 then some (vs 5) else none)
  let (hdr,_) ← Compute.readHeader (c.program.map UInt8.toFin)
  return ⟨c.program,vs 0,c.leafHash,if annex then some (vs 3) else none,physical annex w,hdr.declared⟩

theorem output_eq (annex : Bool) (vs : Fields UInt8) :
    let w := fun i => (vs i).length
    let f := InputFields.field w
    let a := assignment (InputFields.bytes vs)
    read annex w (payload f).length ((output annex w f).eval a) = spec annex w vs := by
  let w := fun i => (vs i).length
  let f := InputFields.field w
  let a := assignment (InputFields.bytes vs)
  let c := candidate f
  have val (i : Fin 7) : (f i).map (byte a) = vs i := InputFields.field_eq vs i
  have size (i : Fin 7) : (f i).length = w i := by simpa using congrArg List.length (val i)
  have ok := gate_eq a annex w f
  rw [val, val] at ok
  have d : byte a ((f 6).headD (literal 0)) = (vs 6).headD 0 := by
    rw [← List.headD_map (f := byte a), val]; rfl
  have chosen := Candidate.receipt_eq a (f 1) ((f 2).drop 1) (f 4) (f 5) ((f 6).headD (literal 0))
  rw [size, size, d, List.map_drop, val, val, val, val] at chosen
  have isRaw := Candidate.raw_tag a (f 1) ((f 2).drop 1) (f 4) (f 5) ((f 6).headD (literal 0))
  rw [List.map_drop, val, val, val] at isRaw
  have chooseHeader : flag a (byteTag c 1) = committed (vs 1) ((vs 2).drop 1) (vs 4) := by
    rw [byteTag,same_eq]; exact isRaw
  have headMeta (i : Fin 7) : HeaderFacts.decode ((HeaderFacts.expression (f i)).eval a) =
      (Compute.readHeader ((vs i).map UInt8.toFin)).map Prod.fst := by
    rw [HeaderFacts.expression_eq, ← val i]
    simp [List.map_map, Function.comp_def]
  have gas := controls ((gate annex w f).eval a) ((header f c).eval a)
    ((ByteOutput.pack (payload f)).eval a)
  change read annex w (payload f).length ((output annex w f).eval a) = spec annex w vs
  let bits := (gate annex w f).eval a ++ ((header f c).eval a ++ (ByteOutput.pack (payload f)).eval a)
  change assemble annex w (bits.getLsbD (37+8*(payload f).length))
      (HeaderFacts.decode (bits.extractLsb' (8*(payload f).length) 37))
      (ByteOutput.read _ (bits.extractLsb' 0 (8*(payload f).length))) = _
  dsimp only [bits]
  rw [gas.1, gas.2.1, gas.2.2, ByteOutput.read_eq,
    show ((gate annex w f).eval a).getLsbD 0 = _ from ok, header, HeaderFacts.select_eq, chooseHeader]
  unfold assemble
  unfold payload
  simp only [List.map_append, val, List.append_assoc]
  unfold w at *
  simp only [List.drop_left, List.take_left]
  rw [candidate, chosen]
  unfold spec Candidate.spec
  cases raw : committed (vs 1) ((vs 2).drop 1) (vs 4) <;> simp only [if_true, if_false, Bool.false_eq_true, headMeta]
  · by_cases dOk : (vs 6).headD 0 = 1 <;>
      simp only [dOk, if_true, if_false, bind, Option.bind_some, Option.bind_none]
    all_goals
      cases good : committed (vs 5) ((vs 2).drop 1) (vs 4) <;>
        cases h5 : Compute.readHeader ((vs 5).map UInt8.toFin) <;>
        cases fr : framing annex (fun i => (vs i).length) (vs 2) (vs 3) <;>
        simp only [h5, Option.map_some, Option.map_none, guard, if_true, Bool.false_eq_true, if_false,
          pure, failure, Option.bind_some, Option.bind_none]
  · cases h1 : Compute.readHeader ((vs 1).map UInt8.toFin) <;> simp [h1]

def circuit (annex : Bool) (w : Sizes) := Circuit.wordProgram (output annex w (InputFields.field w))

def evaluate (annex : Bool) (vs : Fields UInt8) :=
  let w := fun i => (vs i).length
  read annex w (payload (InputFields.field w)).length
    ((circuit annex w).compute (assignment (InputFields.bytes vs)))

theorem evaluate_eq (annex : Bool) (vs : Fields UInt8) : evaluate annex vs = spec annex (fun i => (vs i).length) vs := by
  unfold evaluate circuit
  dsimp only
  rw [Circuit.compute_eq]
  exact output_eq _ _

theorem circuit_eq (annex : Bool) (vs : Fields UInt8) :
    let w := fun i => (vs i).length
    let p := circuit annex w
    (run p.body (p.input (assignment (InputFields.bytes vs)))).map (fun f =>
      read annex w (payload (InputFields.field w)).length (p.read f)) =
      some (spec annex w vs) := by
  let w := fun i => (vs i).length
  let p := circuit annex w
  let a := assignment (InputFields.bytes vs)
  let parse := read annex w (payload (InputFields.field w)).length
  have h := Circuit.wordProgram_eq (output annex w (InputFields.field w)) a
  change (run p.body (p.input a)).map p.read = _ at h
  change (run p.body (p.input a)).map (fun f => parse (p.read f)) = _
  rw [← Function.comp_def (f := parse), ← Option.map_map, h, Option.map_some]
  exact congrArg some (output_eq annex vs)

def fields (stream item control : Bytes) (annex : Option Bytes) (script : Bytes)
    (decoded : Option Bytes) : Fields UInt8 := fun i =>
  (#v[stream,item,control,annex.getD [],script,decoded.getD [],[if decoded.isSome then 1 else 0]] :
    Vector Bytes 7)[i]

private def items (stream item control : Bytes) (annex : Option Bytes) :=
  [stream,item,control] ++ annex.toList

private theorem physical_eq (stream item control : Bytes) (annex : Option Bytes) (script : Bytes)
    (decoded : Option Bytes) :
    physical annex.isSome (fun i => (fields stream item control annex script decoded i).length) =
      Host.witnessSize (items stream item control annex) := by
  cases annex <;> rfl

private def frame (decoder : ReleaseHost.Decoder) (script stream item control : Bytes) (annex : Option Bytes) :=
  let n := Host.witnessSize (items stream item control annex)
  evaluate annex.isSome (fields stream item control annex script (decoder ⟨item.toArray⟩ n))

/-- Structural arity selects either a three-item or four-item layout.
All actual bytes, tags and selected outputs are processed by that body.
The expanded bytes and decoder-success lane are supplied by transport. -/
def authenticate (decoder : ReleaseHost.Decoder) (spent : Host.Output) (w : List Bytes) : Option ReleaseHost.Envelope :=
  match w.reverse with
  | [control,item,stream] => frame decoder spent.script stream item control none
  | [annex,control,item,stream] => frame decoder spent.script stream item control (some annex)
  | _ => none

private theorem frame_eq (decoder : ReleaseHost.Decoder) (script stream item control : Bytes) (annex : Option Bytes) :
    frame decoder script stream item control annex = (do
      let n := Host.witnessSize (items stream item control annex)
      let path := control.drop 1
      guard (item.length ≤ n ∧ n ≤ Compute.blockLimit ∧ path.length % 32 = 0 ∧ path.length ≤ 4096 ∧
        control.headD 0 = 0xdb ∧ annex.all (fun xs => xs.headD 0 == 0x50))
      let c ← Candidate.spec item path script (decoder ⟨item.toArray⟩ n)
      let (hdr,_) ← Compute.readHeader (c.program.map UInt8.toFin)
      return (⟨c.program,stream,c.leafHash,annex,n,hdr.declared⟩ : ReleaseHost.Envelope)) := by
  rw [frame, evaluate_eq]
  let n := Host.witnessSize (items stream item control annex)
  generalize hd : decoder ⟨item.toArray⟩ (Host.witnessSize (items stream item control annex)) = decoded
  let w := fun i => (fields stream item control annex script decoded i).length
  have cost : physical annex.isSome w = n := physical_eq ..
  have condition : framing annex.isSome w control (annex.getD []) =
      decide (item.length ≤ n ∧ n ≤ Compute.blockLimit ∧ (control.drop 1).length % 32 = 0 ∧
        (control.drop 1).length ≤ 4096 ∧ control.headD 0 = 0xdb ∧ annex.all (fun xs => xs.headD 0 == 0x50)) := by
    unfold framing fits
    dsimp only
    rw [cost, List.length_drop]
    change (((control.length-1)%32 == 0 && control.length-1 ≤ 4096 && item.length ≤ n && n ≤ Compute.blockLimit) &&
      (control.headD 0 == 0xdb) && (!annex.isSome || ((annex.getD []).headD 0 == 0x50))) = _
    apply Bool.eq_iff_iff.mpr
    cases annex <;> simp [and_assoc, and_left_comm, and_comm]
  have actual : (if ([if decoded.isSome then 1 else 0] : Bytes).headD 0 = 1
      then some (decoded.getD []) else none) = decoded := by cases decoded <;> rfl
  unfold spec
  change (do
    guard (framing annex.isSome w control (annex.getD []))
    let c ← Candidate.spec item (control.drop 1) script (if ([if decoded.isSome then 1 else 0] : Bytes).headD 0 = 1
      then some (decoded.getD []) else none)
    let (hdr,_) ← Compute.readHeader (c.program.map UInt8.toFin)
    return (⟨c.program,stream,c.leafHash,if annex.isSome then some (annex.getD []) else none,
      physical annex.isSome w,hdr.declared⟩ : ReleaseHost.Envelope)) = _
  rw [condition, actual, cost, show (if annex.isSome then some (annex.getD []) else none) = annex from by cases annex <;> rfl]
  simp only [decide_eq_true_eq, hd, n]

private def admitted (decoder : ReleaseHost.Decoder) (script stream item : Bytes) (control : Bytes)
    (annex : Option Bytes) : Option ReleaseHost.Envelope := do
  guard (annex.all fun v => v.head? == some 0x50)
  let 0xdb :: path := control | none
  guard (path.length%32 == 0 && path.length ≤ 4096)
  let n := Host.witnessSize (items stream item control annex)
  let p ← ReleaseHost.resolveWith decoder (fun p => committed p path script) item n
  let (hdr,_) ← Compute.readHeader (p.map UInt8.toFin)
  return ⟨p,stream,Candidate.tapLeaf p,annex,n,hdr.declared⟩

private theorem head_tag (bs : Bytes) (n : UInt8) (nonzero : n ≠ 0) :
    (bs.headD 0 = n) ↔ bs.head? = some n := by
  cases bs <;> simp_all [Ne.symm nonzero]

private theorem resolved (decoder : ReleaseHost.Decoder) (item path script : Bytes) (n : Nat)
    (bound : item.length ≤ n ∧ n ≤ Compute.blockLimit) :
    Candidate.spec item path script (decoder ⟨item.toArray⟩ n) =
      (ReleaseHost.resolveWith decoder (fun p => committed p path script) item n).map
        (fun p => ⟨p,Candidate.tapLeaf p⟩) := by
  unfold ReleaseHost.resolveWith Candidate.spec
  simp only [bound, guard, bind_pure_comp]
  cases committed item path script <;> simp
  cases decoder ⟨item.toArray⟩ n with
  | none => rfl
  | some extra => cases good : committed extra path script <;> simp [good, Function.comp_def, failure]

private theorem frame_admitted (decoder : ReleaseHost.Decoder) (script stream item control : Bytes) (annex : Option Bytes) :
    frame decoder script stream item control annex = admitted decoder script stream item control annex := by
  rw [frame_eq]
  have last : annex.all (fun xs => xs.headD 0 == 0x50) = (annex.all fun v => v.head? == some 0x50) := by
    cases annex with
    | none => rfl
    | some v => cases v <;> simp
  rw [last]
  by_cases ann : (annex.all fun v => v.head? == some 0x50) = true
  · cases control with
    | nil => simp [admitted, ann, guard, failure]
    | cons t path =>
      by_cases tag : t = 0xdb
      · subst t
        let n := Host.witnessSize (items stream item (219 :: path) annex)
        let doneAt := fun (c : Candidate.Selected) => do
          let (h,_) ← Compute.readHeader (c.program.map UInt8.toFin)
          return (⟨c.program,stream,c.leafHash,annex,n,h.declared⟩ : ReleaseHost.Envelope)
        simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, ann, and_true]
        change (do
          guard (item.length ≤ n ∧ n ≤ Compute.blockLimit ∧ path.length%32 = 0 ∧ path.length ≤ 4096)
          let c ← Candidate.spec item path script (decoder ⟨item.toArray⟩ n)
          doneAt c) = _
        unfold admitted
        simp only [ann, guard, if_true, bind, pure, Option.bind_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        change _ = (do
          guard (path.length%32 = 0 ∧ path.length ≤ 4096)
          let p ← ReleaseHost.resolveWith decoder (fun p => committed p path script) item n
          doneAt ⟨p,Candidate.tapLeaf p⟩)
        by_cases room : item.length ≤ n ∧ n ≤ Compute.blockLimit
        · rw [resolved _ _ _ _ _ room]
          by_cases ok : path.length%32 = 0 ∧ path.length ≤ 4096 <;>
            simp [room.1, room.2, ok, guard, failure, Option.bind_map, Function.comp_def]
        · have noRoom : ¬(item.length ≤ n ∧ n ≤ Compute.blockLimit ∧ path.length%32 = 0 ∧ path.length ≤ 4096) :=
            fun h => room ⟨h.1,h.2.1⟩
          have reject : ReleaseHost.resolveWith decoder (fun p => committed p path script) item n = none := by
            simp [ReleaseHost.resolveWith, room, guard, failure]
          rw [reject, if_neg noRoom]
          by_cases ok : path.length%32 = 0 ∧ path.length ≤ 4096 <;> simp [ok, guard, failure]
      · simp [admitted, ann, tag, guard, failure]
  · simp [admitted, ann, guard, failure]

theorem authenticate_eq (decoder : ReleaseHost.Decoder) (spent : Host.Output) (w : List Bytes) :
    authenticate decoder spent w = ReleaseHost.authenticateUsing Hash.sha256 decoder spent w := by
  unfold authenticate ReleaseHost.authenticateUsing
  generalize h : w.reverse = ws
  have original := congrArg List.reverse h
  simp only [List.reverse_reverse] at original
  subst w
  rcases ws with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩
  · rfl
  all_goals
    cases ha : (a.head? == some 0x50) <;>
      simp [frame_admitted, admitted, items, ha, guard, failure, Candidate.tapLeaf, committed]
  all_goals
    cases a with
    | nil => first | rfl | simp_all
    | cons x tail => simp_all <;> rfl

end RegScript.NanoBase.CompiledEnvelope
