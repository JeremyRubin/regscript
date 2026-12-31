import RegScript.Extensions.StreamingSha
import RegScript.Extensions.TapPath
import RegScript.Extensions.Trim
import RegScript.ReleasePartitions
import RegScript.ReleaseSpend
import RegScript.Verifier.Programs.Extensions

/-! Extended wire instructions share the directory, structural scan, ordinary
execution, call stack and tick accounting of the declared-bank interpreter.
The input provider supplies authenticated paths for eligible script spends. -/
namespace RegScript.Extensions

open ReleaseMachine

/-- Whether a field carries an index is a property of its wire selector. -/
inductive Query where
  | direct (field : TxGet.Field)
  | indexed (field : Nat → TxGet.Field)

def query : UInt8 → Option Query
  | 0 => some (.direct .version)
  | 1 => some (.direct .lockTime)
  | 2 => some (.direct .inputCount)
  | 3 => some (.direct .outputCount)
  | 4 => some (.direct .inputIndex)
  | 5 => some (.direct .hasAnnex)
  | 6 => some (.indexed .inputLeafHash)
  | 7 => some (.indexed .inputPrevout)
  | 8 => some (.indexed .inputSequence)
  | 9 => some (.indexed .inputAmount)
  | 10 => some (.indexed .inputScript)
  | 11 => some (.indexed .outputAmount)
  | 12 => some (.indexed .outputScript)
  | _ => none

/-- The first six base constants already contain the tag digests. -/
def initialStates : List Bytes :=
  StreamingSha.encode StreamingSha.initial ::
    (ReleaseMachine.specialStrings.take 6).map fun h =>
      StreamingSha.encode (StreamingSha.stateOf (h ++ h))

theorem initialStates_length : initialStates.length = 7 := by
  simp [initialStates, specialStrings_length, ReleaseConstantFields.lastID]

theorem tagged_initial {i : Nat} (bound : i < 6) {h : Bytes}
    (tag : ReleaseMachine.specialStrings[i]? = some h) :
    initialStates[i + 1]? =
      some (StreamingSha.encode (StreamingSha.stateOf (h ++ h))) := by
  simp [initialStates, bound, tag]

/-- One tagged state absorbs two copies of a 32-byte tag digest, leaving
no pending bytes. Keep the compression symbolic during kernel checking. -/
private theorem encoded_block (xs : Bytes) (full : xs.length = 64) :
    StreamingSha.encode (StreamingSha.stateOf xs) =
      Sha256Frame.digestBytes (Sha256Core.block (Hash.blockWords Hash.nativeWords)
        Sha256Frame.initial (Sha256Frame.blockWords 0 Sha256Frame.bigWord xs.toArray 0).toArray) ++
        [64,0,0,0,0,0,0,0] := by
  let step := fun (s : StreamingSha.Words) (w : Vector UInt32 16) =>
    Sha256Core.block (Hash.blockWords Hash.nativeWords) s w.toArray
  let blocks := Sha256Frame.blockWords 0 Sha256Frame.bigWord xs.toArray
  change Sha256Frame.digestBytes (((List.range (xs.length / 64)).map blocks).foldl step
    Sha256Frame.initial) ++ Host.le 8 xs.length ++ xs.drop (64 * (xs.length / 64)) = _
  have noTail : xs.drop 64 = [] := by rw [← full, List.drop_length]
  rw [full, show 64 * (64 / 64) = 64 by rfl, noTail, List.append_nil]
  rw [show List.range (64 / 64) = [0] by rfl, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil]
  dsimp only [step, blocks]
  rw [show Host.le 8 64 = [64,0,0,0,0,0,0,0] by rfl]

/-- All seven starting states in the generated native table agree with
the executable interpreter, including their saved byte counts. -/
theorem generated_initial_states :
    RestrictedC.Verifier.Extended.initialStates = initialStates := by
  simp only [RestrictedC.Verifier.Extended.initialStates, initialStates,
    ReleaseMachine.specialStrings, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero]
  have pair (msg : Bytes) := encoded_block (Hash.sha256 msg ++ Hash.sha256 msg) (by simp)
  simp only [pair]
  simp only [StreamingSha.encode, StreamingSha.initial, List.append_nil]
  rw [show Host.le 8 0 = List.replicate 8 0 by rfl]

inductive Opcode where
  | trim | loadPath | txGet | stream | join | chain | tapBranch | initial
  deriving DecidableEq, Repr

private def primary (header : UInt8) : Option Opcode :=
  if header = 0x5f then some .trim
  else if header = 0xcf then some .loadPath
  else if header.toNat / 16 = 1 then some .stream
  else if header.toNat / 16 = 6 then some .join
  else if header.toNat / 16 = 14 then some .chain
  else none

/-- Newly assigned SPECSTR IDs are single-byte CompactSizes. The base
reader continues to reject nonminimal encodings and handle other IDs. -/
def opcode (header : UInt8) (tail : Bytes) : Option Opcode :=
  if let some op := primary header then some op
  else if header.toNat / 16 = 11 then
    match tail.head? with
    | some 0x30 => some .txGet
    | some 0x32 => some .tapBranch
    | _ => none
  else if header.toNat / 16 = 2 then
    match tail with
    | escape :: id :: _ => if escape = 0xff ∧ 16 ≤ id ∧ id ≤ 22 then some .initial else none
    | _ => none
  else none

/-- Consume the family-b kind as part of the operands. The vector limit,
selector validity, bank availability and funding are execution checks. -/
def Opcode.frame (op : Opcode) (dst : Nat) (wire : Bytes) : Option Wire.Frame :=
  match op with
  | .trim => do
    let region ← wire.head?
    Wire.fixed (if region &&& 0x80 = 0 then 3 else 1) wire
  | .loadPath | .initial => Wire.fixed 2 wire
  | .txGet => do
    let field ← wire[1]?
    match query field with
    | none => some .success
    | some (.direct _) => Wire.fixed 2 wire
    | some (.indexed _) => Wire.fixed 3 wire
  | .stream => do
    let fields ← StreamingSha.readFields wire
    Wire.fixed (fields.headerSize + fields.count) wire
  | .join => do
    let field ← wire.head?
    Wire.fixed (1 + field.toNat % 128) wire
  | .chain => Wire.vector 4 wire
  | .tapBranch => if dst < 15 then Wire.fixed 4 wire else none

def reader : ReleaseControl.FrameReader := fun d definition loops header tail =>
  match opcode header tail with
  | some op => (op.frame (header.toNat % 16) tail).map ReleaseControl.Frame.ordinary
  | none => ReleaseControl.frame d definition loops header tail

theorem Opcode.frame_parts (op : Opcode) (dst : Nat) (wire : Bytes) (f : Wire.Frame)
    (read : op.frame dst wire = some f) : f.partitions wire := by
  have fixed (n : Nat) (ok : Wire.fixed n wire = some f) : f.partitions wire := by
    rw [Wire.CPolicyFrame.fixed_prefix] at ok
    split at ok <;> cases ok
    exact (List.take_append_drop n wire).symm
  cases op <;> simp only [Opcode.frame] at read
  · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp read
    exact fixed _ hit
  · exact fixed _ read
  · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp read
    split at hit <;> first | exact fixed _ hit | (cases hit; trivial)
  · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp read
    exact fixed _ hit
  · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp read
    exact fixed _ hit
  · unfold Wire.vector at read
    split at read <;> first | exact fixed _ read | contradiction
  · split at read <;> first | exact fixed _ read | contradiction
  · exact fixed _ read

/-- Every mixed-program frame still partitions exactly its physical
interval, including operands in skipped branches and unused routines. -/
theorem reader_parts (d : ReleaseControl.Directory) (definition : Option Nat) (loops : Nat)
    (header : UInt8) (tail : Bytes) (f : ReleaseControl.Frame)
    (read : reader d definition loops header tail = some f) :
    (f.physical tail).partitions tail := by
  unfold reader at read
  split at read
  · obtain ⟨fr,ok,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Opcode.frame_parts _ _ _ fr ok
  · exact ReleaseControl.frame_parts _ _ _ _ _ _ read

private theorem opcode_append {header : UInt8} {args : Bytes} {op : Opcode}
    (chosen : opcode header args = some op) (rest : Bytes) :
    opcode header (args ++ rest) = some op := by
  cases direct : primary header
  case some => simpa [opcode, direct] using chosen
  match args with
  | _::_::_ => simpa [opcode] using chosen
  | [a] =>
    by_cases family : header.toNat / 16 = 11
    · simpa [opcode, family] using chosen
    simp [opcode, direct, family] at chosen
  | [] => simp [opcode, direct] at chosen

private theorem framed_opcode {header : UInt8} {wire args rest : Bytes} {op : Opcode}
    (chosen : opcode header wire = some op)
    (read : op.frame (header.toNat % 16) wire = some (.op args rest)) :
    opcode header args = some op := by
  have splitWire : wire = args ++ rest := Opcode.frame_parts _ _ _ _ read
  have long {n : Nat} (ok : Wire.fixed n wire = some (.op args rest)) (large : 2 ≤ n) :
      opcode header args = some op := by
    have len : args.length = n := by
      rw [Wire.CPolicyFrame.fixed_prefix] at ok
      split at ok <;> cases ok
      simp [Nat.min_eq_left (by assumption : n ≤ wire.length)]
    rw [splitWire] at chosen
    cases args with
    | nil => simp at len; omega
    | cons a tail =>
      cases tail with
      | nil => simp at len; omega
      | cons b more =>
        have same : opcode header ((a::b::more) ++ rest) = opcode header (a::b::more) := by
          simp [opcode]
        exact same.symm.trans chosen
  cases direct : primary header
  case some => simpa [opcode, direct] using chosen
  have secondary : op = .txGet ∨ op = .tapBranch ∨ op = .initial := by
    simp only [opcode, direct] at chosen
    repeat' first | split at chosen | contradiction | (cases chosen; simp)
  rcases secondary with rfl | rfl | rfl <;> simp only [Opcode.frame] at read
  · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp read
    split at hit
    · cases hit
    · exact long hit (by decide)
    · exact long hit (by decide)
  · split at read <;> first | contradiction | exact long read (by decide)
  · exact long read (by decide)

/-- Classifying the framed operand bytes during execution gives the
same handler as classifying the entire unread program during preflight. -/
theorem reader_matches_execution (d : ReleaseControl.Directory) (definition : Option Nat)
    (loops : Nat) (header : UInt8) (tail args rest : Bytes)
    (read : reader d definition loops header tail = some (.ordinary (.op args rest))) :
    opcode header args = opcode header tail := by
  have parts : tail = args ++ rest := reader_parts _ _ _ _ _ _ read
  unfold reader at read
  cases chosen : opcode header tail with
  | some op =>
    simp [chosen] at read
    exact framed_opcode chosen read
  | none =>
    cases hit : opcode header args with
    | none => rfl
    | some op =>
      rw [parts, opcode_append hit] at chosen
      contradiction

private def region : Op Nat := do
  let id := (← codeByte).toNat
  guard (id < 64)
  return id

def txGet (ctx : TxGet.Context) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let selector ← liftM (query (← codeByte))
  let field ← match selector with
    | .direct field => pure field
    | .indexed field => do pure (field (← ReleaseWords.readNumber (effects ord)).toNat)
  let (value, ticks) ← liftM (TxGet.read ctx field)
  debit (ticks - 1)
  write dst value

/-- An indexed start is local to CHAIN. The selector denotes a single
byte at the active ordinal, with no wrapping or implicit zero fill. -/
def chainStart (ord : Option Nat) (sel : UInt8) : Op Bytes := do
  if 0x31 ≤ sel ∧ sel ≤ 0x3f then
    let i ← liftM ord
    let digits ← source ord (sel - 0x31)
    return [← liftM digits[i]?]
  source ord sel

/-- Resolve both sources before a vector pop. The width determines
the witness draw even if the state already reached the last step. -/
def chain (host : ReleaseMachine.Host) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let stateSel ← codeByte
  let startSel ← codeByte
  let stop := (← codeByte).toNat
  let packed := (← codeByte).toNat
  let width := 1 + packed / 32
  let size := 1 + packed % 32
  let state ← if stateSel = 0xff then takeStream size else source ord stateSel
  let start ← chainStart ord startSel
  withIndex false start fun first => do
    let parts ← segments ord
    let pre := parts.flatten.length
    guard (parts.length ≤ 62 ∧ pre + width + size ≤ 1024 ∧ state.length = size ∧ first ≤ stop)
    let rounds := stop - first
    debit (Compute.chain pre parts.length width size rounds)
    let digest ← liftM (CSource.ReleaseHashRounds.chain false host.context parts width size first stop state)
    hashCount rounds (rounds * VM.blocks (pre + width + size))
    write dst digest

/-- Execution begins after the primary header. The shared instruction
loop has already charged one dispatch tick, including for TRIM ALL. -/
def Opcode.perform (op : Opcode) (ctx : TxGet.Context) (host : ReleaseMachine.Host)
    (ord : Option Nat) (dst : Nat) : Op Unit := do
  match op with
  | .trim => Trim.trim ord
  | .loadPath =>
    let bank ← region
    TapPath.loadPath ctx bank (← ReleaseWords.readNumber (effects ord)).toNat
  | .txGet =>
    let _ ← codeByte
    Extensions.txGet ctx ord dst
  | .stream => StreamingSha.stream dst ord
  | .join => StreamingSha.join dst ord
  | .chain => Extensions.chain host ord dst
  | .tapBranch =>
    let _ ← codeByte
    let node ← source ord (← codeByte)
    let bank ← region
    let count ← ReleaseWords.readNumber (effects ord)
    if valid : dst < 15 then TapPath.tapBranch ⟨dst, valid⟩ node bank count.toNat
    else failure
  | .initial =>
    let _ ← codeByte
    let id := (← codeByte).toNat
    write dst (← liftM initialStates[id - 16]?)

def services (ctx : TxGet.Context) (host : ReleaseMachine.Host) : ReleaseControl.Effects State :=
  {ReleaseInterpreter.effects host with
    ordinary := fun ords offset header args =>
      match opcode header args with
      | some op => framed (op.perform ctx host ords.head? (header.toNat % 16)) args
      | none => ordinary host ords offset header args}

def run (ctx : TxGet.Context) :=
  ReleaseInterpreter.runWithEffects (services ctx) reader

/-- The validated transaction, current index and annex are shared with
SIGHASH. The host supplies the selected paths from that same transaction. -/
def execute (tx : Host.Tx) (idx : UInt32) (e : ReleaseHost.Envelope)
    (paths : Fin tx.inputs.length → Option TxGet.AuthenticatedPath) (ticks : Nat) :
    Option State := do
  if h : idx.toNat < tx.inputs.length then
    let input := tx.inputs[idx.toNat]
    let ctx := ReleaseHost.context tx idx input e
    let entry := Compute.entry e.program.length
    guard (entry ≤ ticks)
    let host : ReleaseMachine.Host := {
      context := ctx, program := e.program, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg) }
    run ⟨tx, ⟨idx.toNat,h⟩, e.annex.isSome, paths⟩ host e.program e.stream (ticks-entry)
  else none

private def testTx : Host.Tx :=
  ⟨2, 0, [⟨Vector.replicate 32 0, 7, ⟨1000, [0x51]⟩, 0xfffffffd⟩],
    [⟨258, [0x51, 0x00]⟩, ⟨300, [0x51]⟩]⟩

private def selected : TxGet.AuthenticatedPath :=
  ⟨Vector.replicate 32 2, [List.replicate 32 1, List.replicate 32 255], by simp, by decide⟩

private def spend (program : Bytes) (ticks : Nat := 100) (witness : Bytes := []) : Option State :=
  let env : ReleaseHost.Envelope := ⟨program, witness, selected.leaf.toArray.toList, none, 0, none⟩
  execute testTx 0 env (fun _ => some selected) ticks

-- TXGET, LOADPATH, COUNT, PATH TAPBRANCH, then reload and trim the bank.
private def foldPath : Bytes :=
  [1, 32, 128, 1, 0xb0, 0x30, 6, 0x10, 0xcf, 0, 0x10, 0xb1, 0x90,
   0xb2, 0x32, 0, 0, 1, 0xcf, 0, 0x10, 0x5f, 0, 0x10, 0x10, 0x5f, 0x80, 0xb3, 0x90]

#guard (spend foldPath 43).map (fun s =>
    (s.remaining, s.dispatched, s.hashCalls, s.hashBlocks, s.registers 1, s.registers 2,
     s.registers 3)) == some (0, 8, 2, 6, ReleaseWords.word 2,
    VM.bigEndian 0xec8334cc23395f82c5bfabdc4d439911a67d923420c6d0478e954a8075e393c0 32,
    ReleaseWords.word 0)
#guard (spend foldPath 42).isNone

-- Stream 1024 zeros from IV, then finalize using the updated r0.
private def longHash : Bytes :=
  [0, 0x10, 0, 5, 0x20, 0x21, 0x21, 0x21, 0x21, 0x11, 31, 2, 0x80, 0x10]

#guard (spend longHash 27).map (fun s =>
    (s.remaining, s.dispatched, s.hashBlocks, s.registers 1)) == some (0, 2, 17,
    VM.bigEndian 0xc55b90509b8cb9bac53fbdddfc93d4e572685c509f1218423c43a5d6013bbd48 32)
#guard (spend longHash 26).isNone

-- TXGET pushes two leaf hashes. The grouped pop feeds the TapBranch state.
private def tagged : Bytes :=
  [0, 0x20, 0xff, 18, 0xbf, 0x30, 6, 0x10, 0xbf, 0x30, 6, 0x10, 0x11, 31, 2, 0x80, 0x81]

#guard (spend tagged 20).map (fun s =>
    (s.remaining, s.hashBlocks, s.registers 1)) == some (0, 2,
    VM.bigEndian 0xf56b1ce9dd5a4ce442b0bfb2a78757ec51b4be11f71daa56dd9ccb5a9f038c5d 32)
#guard (spend tagged 19).isNone

-- Indexed reads inside a loop and a called routine use the same transaction.
#guard (spend [0, 0x50, 1, 4, 0xb1, 0x30, 11, 0x30] 7).map (fun s =>
    (s.registers 1, s.remaining)) == some (Host.le 8 300, 0)
#guard (spend [8, 0x40, 0xb1, 0x30, 11, 0x10, 0x5c, 0] 5).map (fun s =>
    (s.registers 1, s.remaining)) == some (Host.le 8 258, 0)

-- Only an unassigned field or string can short-circuit the failing VERIFY.
#guard (spend [0, 0xb0, 0x30, 13, 0x52, 0x20] 1).map State.dispatched == some 0
#guard (spend [0, 0x20, 0xff, 23, 0x52, 0x20] 1).map State.dispatched == some 0
#guard (spend [0, 0xb0, 0x30, 0, 0x52, 0x20]).isNone
#guard (spend [0, 0x20, 0xff, 16, 0x52, 0x20]).isNone
#guard (spend [0, 0x20, 0xff, 0xfd, 16, 0]).isNone
#guard (spend [0, 0xb0, 0x30, 6]).isNone
#guard (spend [0, 0xb0, 0x30, 6, 0x11]).isNone
#guard (spend [0, 0x5f, 0x80] 1).isNone
#guard (spend [0, 0x5f, 0xc0]).isNone

-- Dead arms still need complete frames, even when a selector looks like SUCCESS.
#guard (spend [0, 0x53, 0x11, 0, 2, 0xcf, 0]).isNone
#guard (spend [0, 0x53, 0x11, 0, 5, 0xbf, 0x32, 0, 0, 0]).isNone
#guard (spend [0, 0x53, 0x11, 0, 5, 0x10, 0, 3, 0, 0xf0]).isNone
#guard (spend [0, 0x53, 0x11, 0, 5, 0x10, 0, 2, 0, 0xf0]).map State.dispatched == some 1
#guard (spend [0, 0x53, 0x11, 0, 3, 0x60, 0x81, 0xf0]).map State.dispatched == some 1

-- Reserved selector counts and nonminimal state encodings fail preflight.
#guard (spend [0, 0x10, 0, 0xc8, 0xf0]).isNone
#guard (spend [0, 0x10, 0, 7, 0, 0, 0xf0]).isNone
#guard (spend [0, 0x10, 31, 1, 0xa0, 0xf0]).isNone
#guard (spend [0, 0x10, 1, 1, 0x20, 0xf0]).isNone
#guard (spend [0, 0xb0, 0x31]).map State.dispatched == some 0

-- Framing before JOIN and hashing raw agrees with streaming the fields separately.
private def frameSplit : Bytes :=
  [0, 0x60, 0x82, 0x20, 0x10, 0x11, 0x2f, 0, 0x12, 0, 0xc2, 0x20, 0x20,
   0x12, 15, 0xc2, 0x82, 0x10, 0xc1, 2]

#guard (spend frameSplit).map (fun s => (s.registers 0, s.registers 1, s.hashBlocks)) ==
  some (List.replicate 15 0 ++ [1, 0], VM.bigEndian 0x942aacd38dc88cdcad270e4ca0fa2a14 16, 2)
#guard (spend [0, 0x60, 0x82, 0x21, 0x21]).isNone
#guard (spend [0, 0x60, 0x02, 0x21, 0x21]).map (fun s => (s.registers 0).length) == some 512

-- The first digit advances one step. The second returns its witness byte unchanged.
private def chainDigits : Bytes :=
  [0, 0x20, 2, 0, 1, 0x50, 1, 6, 0xef, 0xff, 0x31, 1, 0, 0, 0x61, 1, 0x81]

#guard (spend chainDigits 18 [0x42, 0x43]).map (fun s =>
    (s.remaining, s.dispatched, s.hashCalls, s.hashBlocks, s.registers 1)) ==
  some (0, 5, 1, 1, [0x87, 0x43])
#guard (spend chainDigits 17 [0x42, 0x43]).isNone
#guard (spend chainDigits 18 [0x42]).isNone
#guard (spend [0, 0x20, 1, 1, 0xe1, 0x10, 0x31, 1, 0, 0]).isNone
#guard (spend [0, 0x50, 0, 6, 0xe1, 0x10, 0x31, 1, 0, 0]).isNone

end RegScript.Extensions
