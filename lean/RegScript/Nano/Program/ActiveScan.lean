import RegScript.Nano.Program.Frame
import RegScript.Extensions.Instructions

namespace RegScript.NanoBase.ActiveScan
open ReleaseControl
open Extensions (Opcode)

/-- The high nibble routes the vector families. TRIM and LOADPATH
occupy individual slots in otherwise unrelated families. -/
private def primary (h : UInt8) : Option Opcode :=
  match h.toNat / 16 with
  | 1 => some .stream
  | 5 => if h.toNat % 16 = 15 then some .trim else none
  | 6 => some .join
  | 12 => if h.toNat % 16 = 15 then some .loadPath else none
  | 14 => some .chain
  | _ => none

private def fallback (h : UInt8) : Option Opcode :=
  if h = 0x5f then some .trim
  else if h = 0xcf then some .loadPath
  else if h.toNat / 16 = 1 then some .stream
  else if h.toNat / 16 = 6 then some .join
  else if h.toNat / 16 = 14 then some .chain
  else none

private theorem primary_eq (h : UInt8) : primary h = fallback h := by
  have table : ∀ i : Fin 256, primary i.val.toUInt8 = fallback i.val.toUInt8 := by decide +kernel
  simpa using table ⟨h.toNat,h.toNat_lt⟩

def opcode (h : UInt8) (tail : Bytes) : Option Opcode :=
  if let some op := primary h then some op
  else if h.toNat / 16 = 11 then
    match tail.head? with
    | some 0x30 => some .txGet
    | some 0x32 => some .tapBranch
    | _ => none
  else if h.toNat / 16 = 2 then
    match tail with
    | escape :: id :: _ => if escape = 0xff ∧ 16 ≤ id ∧ id ≤ 22 then some .initial else none
    | _ => none
  else none

theorem opcode_eq (h : UInt8) (tail : Bytes) : opcode h tail = Extensions.opcode h tail := by
  unfold opcode
  rw [primary_eq]
  rfl

/-- Preflight only needs the total operand extent. It checks the state
flag and the long-count escape even in skipped arms. -/
def streamWidth (wire : Bytes) : Option Nat := do
  let field := (← wire[0]?).toNat
  if field ≥ 32 then return 1 + field / 32
  let code := (← wire[1]?).toNat
  if code = 0 ∨ (8 ≤ code ∧ code ≤ 0xc0) then return 2 + code % 128
  guard (code ≤ 0xc7)
  let flag ← wire[2]?
  guard (if flag < 128 then field = 0 else flag &&& 0x7f ≠ 0x20)
  let short := code % 8
  if short < 7 then return 3 + (short - 1)
  let count := (← wire[3]?).toNat
  guard (6 ≤ count)
  return 4 + count

theorem streamWidth_eq (wire : Bytes) : streamWidth wire =
    (Extensions.StreamingSha.readFields wire).map (fun f => f.headerSize + f.count) := by
  have branch (p : Prop) [Decidable p] (x y : Option Extensions.StreamingSha.Fields) (k : _ → Nat) :
      (if p then x else y).map k = if p then x.map k else y.map k := by split <;> rfl
  simp only [streamWidth, Extensions.StreamingSha.readFields, bind, Option.map_bind,
    Function.comp_def, branch, pure, Option.map_some]

private def fixed (n : Nat) (wire : Bytes) : Option Wire.Frame := do
  let (args, rest) ← Framing.span n wire
  return .op args rest

private theorem fixed_eq : fixed = Wire.fixed := by
  rw [show fixed = fun n wire => do
      let (args, rest) ← Framing.span n wire
      return Wire.Frame.op args rest from rfl, Framing.span_eq]
  rfl

private def txWidth (field : UInt8) : Option Nat :=
  if field.toNat ≥ 15 then none
  else if 6 ≤ field.toNat ∧ field.toNat < 13 then some 3 else some 2

private theorem txWidth_eq (field : UInt8) :
    txWidth field = (Extensions.query field).map
      (fun | .direct _ => 2 | .indexed _ => 3) := by
  have table : ∀ i : Fin 256, txWidth i.val.toUInt8 = (Extensions.query i.val.toUInt8).map
      (fun | .direct _ => 2 | .indexed _ => 3) := by decide +kernel
  simpa using table ⟨field.toNat,field.toNat_lt⟩

def frame (op : Opcode) (dst : Nat) (wire : Bytes) : Option Wire.Frame :=
  match op with
  | .trim => do
    let region ← wire.head?
    fixed (if region &&& 0x80 = 0 then 3 else 1) wire
  | .loadPath | .initial => fixed 2 wire
  | .txGet => do
    let field ← wire[1]?
    match txWidth field with
    | none => some .success
    | some n => fixed n wire
  | .stream => do fixed (← streamWidth wire) wire
  | .join => do fixed (1 + (← wire.head?).toNat % 128) wire
  | .chain => do fixed (5 + (← wire[4]?).toNat) wire
  | .tapBranch => if dst < 15 then fixed 4 wire else none

theorem frame_eq (op : Opcode) (dst : Nat) (wire : Bytes) :
    frame op dst wire = op.frame dst wire := by
  cases op <;> simp only [frame, Opcode.frame, fixed_eq, streamWidth_eq, txWidth_eq,
    bind, Option.bind_map, Function.comp_def, Wire.vector] <;> try rfl
  · cases wire[1]? with
    | none => rfl
    | some field =>
      simp only [Option.bind_some]
      cases Extensions.query field with
      | none => rfl
      | some q => cases q <;> rfl
  · cases wire[4]? <;> rfl

def reader : FrameReader := fun d mode loops h tail =>
  match opcode h tail with
  | some op => (frame op (h.toNat % 16) tail).map ReleaseControl.Frame.ordinary
  | none => Extensions.Alu.scan h tail fun _ => CompiledScan.read d mode loops h tail

theorem reader_eq : reader = Extensions.reader := by
  funext d mode loops h tail
  simp only [reader, Extensions.reader, opcode_eq, frame_eq, CompiledScan.read_eq, Scanner.frame_eq]
  cases Extensions.opcode h tail <;> rfl

theorem partitions : ProgramTokens.Partitions reader := by
  rw [reader_eq]
  exact Extensions.reader_parts

def source (d : Directory) (mode : Option Nat) (wire : Bytes) :=
  ProgramTokens.sourceUsing reader d mode wire

def scan (d : Directory) (mode : Option Nat) (wire : Bytes) :=
  ProgramFrame.read wire.length (source d mode wire) mode.isSome

private def packed (d : Directory) (mode : Option Nat) (wire : Bytes) :=
  ProgramTokens.range (source d mode wire) mode.isSome wire.length 0 wire.length ⟨0,0⟩ []

@[csimp] theorem scan_packed : scan = packed := by
  funext d mode wire
  exact ProgramFrame.read_eq _ _ _ (ProgramTokens.sourceUsing_fits partitions d mode wire)

theorem scan_eq (d : Directory) (mode : Option Nat) (wire : Bytes) :
    scan d mode wire = ReleaseControl.scan d mode wire reader := by
  rw [scan_packed]
  exact ProgramTokens.scanUsing_eq partitions d mode wire

end RegScript.NanoBase.ActiveScan
