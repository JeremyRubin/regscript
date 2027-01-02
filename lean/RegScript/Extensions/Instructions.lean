import RegScript.Extensions.Packing
import RegScript.Extensions.StreamingSha
import RegScript.Extensions.TapPath
import RegScript.Extensions.Trim
import RegScript.ReleasePartitions
import RegScript.ReleaseInterpreter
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
  | 13 => some (.direct .spendingTotal)
  | 14 => some (.direct .txFee)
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

/-- The first field identifies TXGET and the seven SHA starting states
inside the unary family. Other unary rows use ordinary execution. -/
def opcode (header : UInt8) (tail : Bytes) : Option Opcode :=
  if let some op := primary header then some op
  else if header.toNat / 16 = 11 then
    if tail.head? = some 0x32 then some .tapBranch else none
  else if header.toNat / 16 = 13 then
    match tail.head? with
    | some tag =>
      if 0x38 ≤ tag ∧ tag ≤ 0x3e then some .initial
      else if tag / 16 = 4 then some .txGet else none
    | none => none
  else none

def shortChain (tag : UInt8) : Bool := 0x80 ≤ tag && tag < 0xf0

def chainWidth (wire : Bytes) : Option Nat := do
  let first ← wire.head?
  if shortChain first then return 4 + first.toNat / 16 % 8
  return 5 + (← wire[4]?).toNat

/-- Include the selector byte in the operand span. The vector limit,
selector validity, bank availability and funding are execution checks. -/
def Opcode.frame (op : Opcode) (dst : Nat) (wire : Bytes) : Option Wire.Frame :=
  match op with
  | .trim => do
    let region ← wire.head?
    Wire.fixed (if region &&& 0x80 = 0 then 3 else 1) wire
  | .loadPath => Wire.fixed 2 wire
  | .initial => Wire.fixed 1 wire
  | .txGet => do
    let tag ← wire.head?
    match query (tag % 16) with
    | none => some .success
    | some (.direct _) => Wire.fixed 1 wire
    | some (.indexed _) => Wire.fixed 2 wire
  | .stream => do
    let fields ← StreamingSha.readFields wire
    Wire.fixed (fields.headerSize + fields.count) wire
  | .join => do
    let field ← wire.head?
    Wire.fixed (1 + field.toNat % 128) wire
  | .chain => do Wire.fixed (← chainWidth wire) wire
  | .tapBranch => if dst < 15 then Wire.fixed 4 wire else none

def reader : ReleaseControl.FrameReader := fun d definition loops header tail =>
  match opcode header tail with
  | some op => (op.frame (header.toNat % 16) tail).map ReleaseControl.Frame.ordinary
  | none => Packing.scan header tail fun _ => ReleaseControl.frame d definition loops header tail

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
  · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp read
    exact fixed _ hit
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
  · rcases Packing.scan_cases read with read | rfl | ⟨args,rest,rfl,rfl⟩
    · exact ReleaseControl.frame_parts _ _ _ _ _ _ read
    · trivial
    · rfl

private theorem opcode_append {header : UInt8} {args : Bytes} {op : Opcode}
    (chosen : opcode header args = some op) (rest : Bytes) :
    opcode header (args ++ rest) = some op := by
  cases direct : primary header
  case some => simpa [opcode, direct] using chosen
  cases args with
  | cons a tail => simpa [opcode] using chosen
  | nil => simp [opcode, direct] at chosen

private theorem framed_opcode {header : UInt8} {wire args rest : Bytes} {op : Opcode}
    (chosen : opcode header wire = some op)
    (read : op.frame (header.toNat % 16) wire = some (.op args rest)) :
    opcode header args = some op := by
  have splitWire : wire = args ++ rest := Opcode.frame_parts _ _ _ _ read
  have long {n : Nat} (ok : Wire.fixed n wire = some (.op args rest)) (large : 1 ≤ n) :
      opcode header args = some op := by
    have len : args.length = n := by
      rw [Wire.CPolicyFrame.fixed_prefix] at ok
      split at ok <;> cases ok
      simp [Nat.min_eq_left (by assumption : n ≤ wire.length)]
    rw [splitWire] at chosen
    cases args with
    | nil => simp at len; omega
    | cons a tail => simpa [opcode] using chosen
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

def region : Op Nat := do
  let id := (← codeByte).toNat
  guard (id < 64)
  return id

/-- The eight wire bytes returned by amount and fee selectors
can be read from any register or inline bank without conversion. -/
theorem amount_numeric (amount : UInt64) (sel : UInt8)
    (stored : sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat < 128) :
    ReleaseWords.numeric sel (Host.le 8 amount.toNat) = some amount := by
  have wire : Host.le 8 amount.toNat = ReleaseWords.word amount.toNat := by
    simp [Host.le, ReleaseWords.word, VM.bigEndian, List.map_reverse]
  rw [wire]
  have fits : amount.toNat < 256^8 := amount.toNat_lt
  simp [ReleaseWords.numeric, stored, ReleaseWords.word, guard, VM.unsigned_bigEndian _ _ fits]

/-- SUB on the two unindexed amount words recovers the sum of all
output amounts without modular wraparound. -/
theorem spending_sub_fee (ctx : TxGet.Context) (fits : TxGet.spendingTotal ctx.tx < 2^64)
    (funded : TxGet.outputTotal ctx.tx ≤ TxGet.spendingTotal ctx.tx) :
    (do
      let spent ← TxGet.read ctx .spendingTotal
      let fee ← TxGet.read ctx .txFee
      let x ← ReleaseWords.numeric 0 spent
      let y ← ReleaseWords.numeric 1 fee
      return ReleaseWords.word (x - y).toNat) = some (Host.le 8 (TxGet.outputTotal ctx.tx)) := by
  have numeric (n : Nat) (small : n < 2^64) (sel : UInt8) (reg : sel.toNat < 15) :
      ReleaseWords.numeric sel (Host.le 8 n) = some n.toUInt64 := by
    simpa only [UInt64.toNat_ofNat_of_lt' small] using amount_numeric n.toUInt64 sel (.inl reg)
  obtain ⟨spent, fee⟩ := TxGet.totals_eq ctx fits funded
  have bound : TxGet.spendingTotal ctx.tx - TxGet.outputTotal ctx.tx < 2^64 := by omega
  simp only [spent, fee, bind, Option.bind_some, numeric _ fits 0 (by decide),
    numeric _ bound 1 (by decide), pure, Option.some.injEq]
  rw [← UInt64.ofNat_sub (Nat.sub_le ..), Nat.sub_sub_self funded,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt funded fits)]
  simp [Host.le, ReleaseWords.word, VM.bigEndian, List.map_reverse]

def txGet (ctx : TxGet.Context) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let selector ← liftM (query ((← codeByte) % 16))
  let field ← match selector with
    | .direct field => pure field
    | .indexed field => do pure (field (← ReleaseWords.readNumber (effects ord)).toNat)
  let value ← liftM (TxGet.read ctx field)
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
  | .txGet => Extensions.txGet ctx ord dst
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
    let tag ← codeByte
    write dst (← liftM initialStates[tag.toNat - 0x38]?)

/-- CHAIN stores the selector count inside its state tag whenever possible.
The physical extent has already been recorded by the reader. Only execution
checks whether an otherwise well-framed long spelling was necessary. -/
def Opcode.operands (op : Opcode) (args : Bytes) : Option Bytes := do
  if op != .chain then return args
  let state :: start :: stop :: widths :: rest := args | none
  if shortChain state then
    return Packing.node state :: start :: stop :: widths :: (state / 16 % 8) :: rest
  let count ← rest.head?
  guard (count ≥ 7 ∨ !Packing.regOrWitness state)
  return args

def services (ctx : TxGet.Context) (host : ReleaseMachine.Host) : ReleaseControl.Effects State :=
  {ReleaseInterpreter.effects host with
    ordinary := fun ords offset header args =>
      match opcode header args with
      | some op =>
        match op.operands args with
        | some fields => framed (op.perform ctx host ords.head? (header.toNat % 16)) fields
        | none => fun _ => none
      | none =>
        match Packing.operands header args with
        | some (h, operands) => ordinary host ords offset h operands
        | none => fun _ => none}

def run (ctx : TxGet.Context) :=
  ReleaseInterpreter.runWithEffects (services ctx) reader

end RegScript.Extensions
