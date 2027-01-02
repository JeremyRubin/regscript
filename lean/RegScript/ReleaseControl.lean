import RegScript.ReleaseReductionFields
import RegScript.ReleaseEqualFields
import RegScript.ReleaseEffectFields
import RegScript.ReleaseHashFields
import RegScript.ReleaseProductFields
import RegScript.ReleaseSliceFields
import RegScript.ReleaseConstantFields
import RegScript.ReleaseDirectory
import RegScript.ReleaseBatch
import RegScript.RoutineDepth
import RegScript.SignatureSite

namespace RegScript.ReleaseControl

abbrev Bytes := List UInt8
abbrev Directory := ReleaseDirectory.Directory
abbrev Depth := RoutineDepth.Frames

inductive BankAge where
  | indexed (operand : UInt8) (extension : Nat)
  | cursor (selector argument : Nat)
deriving Repr, DecidableEq

structure Direct where
  target : ReleaseBatch.Call
  banks : Bytes
  restore : Option Nat
deriving Repr

inductive Atom where
  | ordinary (header : UInt8) (arguments : Bytes)
  | bank (dst kind id : Nat) (age : Option BankAge)
  | call (direct : Direct)
  | batch (schedule : ReleaseBatch.Batch)
deriving Repr

inductive Instr where
  | atom (offset : Nat) (a : Atom)
  | branch (condition : UInt8) (yes no : List Instr)
  | loop (last : UInt8) (size : Nat) (body : List Instr)
deriving Repr

inductive Frame where
  | ordinary (framed : Wire.Frame)
  | special (atom : Atom) (rest : Bytes)

def bankBody (bindings : Bytes) (dst kind id : Nat) (rest : Bytes)
    (readU32 : Bytes → Option (Nat × Bytes)) : Option Frame := do
  if kind / 16 = 4 || (kind = 0xa0 || kind = 166) then
    let age :: bs := rest | none
    if 0xf0 ≤ age.toNat ∧ age.toNat ≤ 0xf7 then
      let upper :: bs := bs | none
      return .special (.bank dst kind id (some (.indexed age upper.toNat))) bs
    if age = 0xf8 then
      let (selector, bs) ← readU32 bs
      let (argument, bs) ← readU32 bs
      guard (selector ≠ 0 ∧ bindings[(selector-1)/2]? = some id.toUInt8)
      return .special (.bank dst kind id (some (.cursor selector argument))) bs
    if age = 0xff then
      let (distance, bs) ← readU32 bs
      return .special (.bank dst kind id (some (.indexed age distance))) bs
    return .special (.bank dst kind id (some (.indexed age 0))) bs
  return .special (.bank dst kind id none) rest

def bankFrame (bindings : Bytes) (dst kind : Nat) (rest : Bytes)
    (readU32 : Bytes → Option (Nat × Bytes) := ReleaseBatch.u32) : Option Frame := do
  guard (dst < 15)
  let (id, rest) ← if kind ≥ 0xa0 then
    match rest with
    | [] => none
    | i::bs => some (i.toNat, bs)
    else some (kind % 16, rest)
  bankBody bindings dst kind id rest readU32

def policy (header kind : UInt8) (args : Bytes) : Option Wire.Frame := do
  if let some form := ReleaseSliceFields.policyForm kind then
    return ← ReleaseSliceFields.frame form [kind] args
  if ReleaseProduct.handles kind then Wire.fixed (ReleaseProduct.width kind) (kind::args) else
  if 0x2a ≤ kind.toNat && kind.toNat ≤ 0x2e then
    let n := if kind.toNat ≤ 0x2b then 1 else if kind.toNat = 0x2c then 2 else 3
    Wire.fixed n (kind::args)
  else Wire.policyFrame header (kind::args)

/-- Slice, product and bank operations take precedence over reserved ranges. -/
def policyMarker (k : Nat) : Bool :=
  !(k=0 || k=22 || k=23) && !(k=12 || (176≤k && k≤191)) &&
    !(64≤k && k≤166) && ((2≤k && k≤11) || (13≤k && k≤21) || (24≤k && k≤35) ||
      (37≤k && k≤41) || 44≤k)

/-- The header width includes the opcode prefix and selector before
the two CompactSize fields. Packed IF uses a single header byte. -/
def branch (args : Bytes) (prefixBytes : Nat := 1) : Option Wire.Frame := do
  let cond :: sizes := args | none
  let (t, sizes) ← VM.readCompact sizes
  let (f, bodies) ← VM.readCompact sizes
  let (yes, rest) ← Wire.span t bodies
  let (no, rest) ← Wire.span f rest
  return .branch cond (prefixBytes + 1 + Wire.compactWidth t + Wire.compactWidth f) yes no rest

/-- Compare stored offsets, never declaration IDs. Aliases of the current
body are markers even when the referenced ID is smaller. -/
def callMarker (d : Directory) (definition : Option Nat) (id : Nat) : Bool :=
  match definition with
  | none => false
  | some start => (d.starts.2[id]?).any (start ≤ ·)

def arities (d : Directory) : Bytes := d.arities.map Nat.toUInt8

def directFrame (d : Directory) (definition : Option Nat) (restore : Bool)
    (tail : Bytes) : Option Frame := do
  guard (!restore || definition.isNone)
  let (call, rest) ← ReleaseBatch.record (arities d) d.cursorBanks.length tail
  guard (call.id < d.routines.length)
  if callMarker d definition call.id then return .ordinary .success
  let mask ← d.returns[call.id]?
  return .special (.call ⟨call, d.cursorBanks, if restore then some mask else none⟩) rest

def batchFrame (d : Directory) (definition : Option Nat) (tail : Bytes) : Option Frame := do
  match ← ReleaseBatch.read (arities d) d.cursorBanks (callMarker d definition) tail with
  | .marker => return .ordinary .success
  | .parsed batch rest => return .special (.batch batch) rest

def frame (d : Directory) (definition : Option Nat) (_loops : Nat) (header : UInt8)
    (tail : Bytes) : Option Frame :=
  if header = 0x5c ∨ header = 0x5e then directFrame d definition (header == 0x5e) tail else
  if header = 0x5d then batchFrame d definition tail else do
  if header = 0x53 then return .ordinary (← branch tail)
  let dst := header.toNat % 16
  if header.toNat / 16 = 1 then return .ordinary (← ReleaseHashFields.frame tail)
  if header.toNat / 16 = 2 then return .ordinary (← ReleaseConstantFields.frame tail)
  if header.toNat / 16 = 9 then return .ordinary (← Wire.fixed 3 tail)
  if header.toNat / 16 = 10 then return .ordinary (← ReleaseReductionFields.frame tail)
  if header.toNat / 16 = 12 then return .ordinary (← ReleaseEqualFields.frame header tail)
  if header.toNat / 16 = 3 then return .ordinary (← ReleaseSliceFields.frame .short [] tail)
  if header.toNat / 16 = 5 ∧ header ≠ 0x50 then return .ordinary (← ReleaseEffectFields.control header tail)
  if header.toNat / 16 != 11 then return .ordinary (← Wire.frame header tail)
  let k :: rest := tail | none
  let kind := k.toNat
  if policyMarker kind then some (.ordinary .success)
  else if 0x40 ≤ kind && kind ≤ 0xa6 then bankFrame d.cursorBanks dst kind rest
  else return .ordinary (← policy header k rest)

inductive Parsed where
  | invalid
  | success
  | code (body : List Instr)
deriving Repr

abbrev FrameReader := Directory → Option Nat → Nat → UInt8 → Bytes → Option Frame

/-- Both IF arms are framed and scanned in wire order. A marker terminates
the scan in either a definition or main. The fuel
counts remaining header bytes along a path through this bounded traversal. -/
def scanRange (d : Directory) (definition : Option Nat) :
    Nat → Nat → Depth → Bytes → List Instr → optParam FrameReader frame → Parsed
  | _, _, _, [], rev, _ => .code rev.reverse
  | 0, _, _, _::_, _, _ => .invalid
  | fuel+1, offset, depth, header::tail, rev, readFrame =>
    match readFrame d definition depth.loops header tail with
    | none => .invalid
    | some (.ordinary .success) => .success
    | some (.special a rest) =>
      scanRange d definition fuel (offset+1+tail.length-rest.length) depth rest (.atom offset a::rev) readFrame
    | some (.ordinary (.op args rest)) =>
      scanRange d definition fuel (offset+1+args.length) depth rest
        (.atom offset (.ordinary header args)::rev) readFrame
    | some (.ordinary (.loop last body rest)) =>
      if depth.loops ≥ RoutineDepth.repeatLimit then .invalid else
      match scanRange d definition fuel (offset+3) {depth with loops := depth.loops+1} body [] readFrame with
      | .code code => scanRange d definition fuel (offset+3+body.length) depth rest
          (.loop last body.length code::rev) readFrame
      | other => other
    | some (.ordinary (.branch cond n yes no rest)) =>
      if depth.branches ≥ RoutineDepth.conditionalLimit then .invalid else
      let inner := {depth with branches := depth.branches+1}
      match scanRange d definition fuel (offset+n) inner yes [] readFrame with
      | .code yesCode =>
        match scanRange d definition fuel (offset+n+yes.length) inner no [] readFrame with
        | .code noCode => scanRange d definition fuel (offset+n+yes.length+no.length)
            depth rest (.branch cond yesCode noCode::rev) readFrame
        | other => other
      | other => other

def scan (d : Directory) (definition : Option Nat) (wire : Bytes) (reader : FrameReader := frame) : Parsed :=
  scanRange d definition wire.length 0 ⟨0,0⟩ wire [] reader

mutual
  /-- Include a frame immediately on entry. Empty bodies increase the
  required depth even when they contain no further instructions. -/
  def traceInstr (outer : Depth) : Instr → List Depth
    | .atom _ _ => []
    | .loop _ _ body =>
      let inner := {outer with loops := outer.loops+1}
      inner :: traceList inner body
    | .branch _ yes no =>
      let inner := {outer with branches := outer.branches+1}
      inner :: (traceList inner yes ++ traceList inner no)
  def traceList (outer : Depth) : List Instr → List Depth
    | [] => []
    | i::is => traceInstr outer i ++ traceList outer is
end

structure Routine where
  code : List Instr
  peak : Depth
deriving Repr

def routineUsing (reader : FrameReader) (d : Directory) (body : Nat × Bytes) : Option Routine := do
  let .code code := scan d (some body.1) body.2 reader | none
  return ⟨code, RoutineDepth.bounds (traceList ⟨0,0⟩ code)⟩

abbrev routine := routineUsing frame

/-- The guard used at a direct CALL or a BATCH record is equivalent to
available frames at every lexical point of the decoded callee. -/
theorem call_depth_iff (code : List Instr) (caller : Depth)
    (hl : caller.loops ≤ RoutineDepth.repeatLimit)
    (hb : caller.branches ≤ RoutineDepth.conditionalLimit) :
    let trace := traceList ⟨0,0⟩ code
    let peak := RoutineDepth.bounds trace
    peak.loops + caller.loops ≤ RoutineDepth.repeatLimit ∧
      peak.branches + caller.branches ≤ RoutineDepth.conditionalLimit ↔
        ∀ p ∈ trace, caller.loops + p.loops ≤ RoutineDepth.repeatLimit ∧
                      caller.branches + p.branches ≤ RoutineDepth.conditionalLimit :=
  RoutineDepth.guard_iff caller _ hl hb

/-- Ordinary callbacks see the innermost-first loop ordinals and the original
main offset. Callees share registers, bank slots, witness cursor and budget. -/
structure Effects (σ : Type) where
  debit : Nat → σ → Option σ
  dispatch : σ → σ
  source : List Nat → UInt8 → σ → Option (Bytes × σ)
  write : Nat → Bytes → σ → Option σ
  peek : Nat → Nat → σ → Option Bytes
  move : Nat → Nat → σ → Option (Nat × σ)
  ordinary : List Nat → Nat → UInt8 → Bytes → σ → Option σ
  bank : List Nat → Nat → Nat → Nat → Option BankAge → σ → Option σ
  restore : Nat → σ → σ → σ
  routineOrdinary : Nat → List Nat → Nat → UInt8 → Bytes → σ → Option σ := fun _ => ordinary

/-- Scanners report positions relative to the current body. Resolve each
ordinary header against the start of its stored span. -/
def Effects.located (e : Effects σ) (d : Directory) : Effects σ :=
  {e with
    ordinary := fun os pc => e.ordinary os (d.starts.1 + pc)
    routineOrdinary := fun id os pc => e.ordinary os (d.starts.2[id]?.getD 0 + pc)}

def Effects.callee (e : Effects σ) (id : Nat) : Effects σ :=
  {e with ordinary := e.routineOrdinary id}

abbrev Invoke (σ : Type) := List Nat → Nat → Nat → σ → Option σ

def callEffects (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) :
    ReleaseBatch.Effects σ :=
  { debit := e.debit, peek := e.peek, move := e.move, write := e.write, dispatch := e.dispatch,
    call := call ords ifs }

/-- The standalone header has paid dispatch. Keep the pre-argument state
available to RESTORE while arguments and nested calls modify working state. -/
def runDirect (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
    (s : σ) (d : Direct) : Option σ := do
  let working ← ReleaseBatch.loadArgs (callEffects e call ords ifs) d.banks d.target.arguments 0 s
  let result ← call ords ifs d.target.id working
  return match d.restore with
    | none => result
    | some mask => e.restore mask s result

def runAtom (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
    (offset : Nat) (s : σ) : Atom → Option σ
  | .ordinary hdr args => e.ordinary ords offset hdr args s
  | .bank dst kind id age => e.bank ords dst kind id age s
  | .call direct => runDirect e call ords ifs s direct
  | .batch batch => ReleaseBatch.execute (callEffects e call ords ifs) batch s

/-- Register and bank conditions require words. Zero vectors are false
at every length. Other sources are true if any byte is nonzero. -/
def branchTruth (selector : UInt8) (xs : Bytes) : Option Bool :=
  if (decide (selector.toNat < 15) || decide (selector.toNat ≥ 64)) && xs.length != 8
  then none
  else if decide (selector.toNat < 32) || decide (selector.toNat ≥ 48)
  then some (xs.any (· != 0)) else some false

mutual
  def execInstr (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
      (s : σ) (i : Instr) : Option σ := do
    let s := e.dispatch (← e.debit 1 s)
    match i with
    | .atom offset a => runAtom e call ords ifs offset s a
    | .branch cond yes no =>
      let (value, s) ← e.source ords cond s
      if ← branchTruth cond value then execList e call ords (ifs+1) s yes
      else execList e call ords (ifs+1) s no
    | .loop last size body =>
      guard (size > 0)
      let s ← e.debit ((size+7)/8) s
      (List.range (last.toNat+1)).foldlM
        (fun state ord => execList e call (ord::ords) ifs state body) s
  def execList (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) :
      σ → List Instr → Option σ
    | s, [] => some s
    | s, i::is => do execList e call ords ifs (← execInstr e call ords ifs s i) is
end

/-- The scan requires each nested call to select an earlier stored
body. The number of IDs bounds active calls, independently of siblings. -/
def invokeFuel (e : Effects σ) (defs : List Routine) : Nat → Invoke σ
  | 0, _, _, _, _ => none
  | fuel+1, ords, ifs, id, s => do
    let r ← defs[id]?
    guard (r.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
           r.peak.branches + ifs ≤ RoutineDepth.conditionalLimit)
    execList (e.callee id) (invokeFuel e defs fuel) ords ifs s r.code

def invoke (e : Effects σ) (defs : List Routine) : Invoke σ :=
  invokeFuel e defs defs.length

end RegScript.ReleaseControl
