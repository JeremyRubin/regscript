import RegScript.Nano.FourH.Frame
import RegScript.Nano.FourH.Symbol
import RegScript.Nano.FourH.Fields
import RegScript.Nano.Program.CompiledHeader
import RegScript.Nano.Encoding.Bytes
import RegScript.SpecializeService
import RegScript.Nano.FourH.Output
import RegScript.Nano.Encoding.Huffman
import RegScript.FourHWire

namespace RegScript.NanoBase.Auth

private def bitRead (b : UInt8) (i : Fin 8) : Nat :=
  (run (.branch i .skip .reject) (fun j : Fin 8 => b.toBitVec.getLsbD j.val)).isSome.toNat

private theorem bitRead_eq (b : UInt8) (i : Fin 8) :
    bitRead b i = (b.toNat >>> i.val) % 2 := by
  have h : ∀ bb : Fin 256, ∀ ii : Fin 8, bitRead bb.val.toUInt8 ii = (bb.val >>> ii.val) % 2 := by
    decide +kernel
  simpa using h b.toFin i

private def packedBits (n : Nat) : FourHWire.Read Nat := fun c => do
  guard (c.bit + n ≤ c.bytes.size * 8)
  let mut value := 0
  for i in [:n] do
    let pos := c.bit + i
    let bit := bitRead c.bytes[pos / 8]! ⟨pos % 8, Nat.mod_lt _ (by decide)⟩
    value := value + (bit <<< i)
  return (value, { c with bit := c.bit + n })

private theorem packedBits_eq : packedBits = FourHWire.bits := by
  funext n c
  simp only [packedBits, FourHWire.bits, bitRead_eq]

def bits (n : Nat) : FourHWire.Read Nat := fun cur =>
  if n ≤ 25 ∧ 8*cur.bytes.size < 2^64 ∧ cur.bit < 2^64 then Fields.read n cur
  else packedBits n cur

theorem bits_eq : bits = FourHWire.bits := by
  funext n cur
  unfold bits
  split
  · rename_i h; exact Fields.read_eq n cur h.1 h.2.1 h.2.2
  · rw [packedBits_eq]

@[csimp] private theorem bits_packed : bits = packedBits := bits_eq.trans packedBits_eq.symm

namespace WireReader
open FourHWire (Read Code order lengths distances)
open Arithmetic
open FourH (Token Distance)

def padding : Read Unit := do
  let c ← get
  let left := c.bytes.size * 8 - c.bit
  guard (left < 8)
  guard ((← bits left) = 0)

theorem padding_eq : padding = FourHWire.padding := by
  unfold padding FourHWire.padding
  rw [bits_eq]

def walkSymbol (code : Code) (width prefixCode first : Nat) : Nat → Read Nat
  | 0 => failure
  | left+1 => do
    let p := add (2*prefixCode) (← bits 1)
    let entries := code[width]!
    if lt p (add first entries.size) then return entries[sub p first]!
    walkSymbol code (add width 1) p (2*add first entries.size) left

theorem walkSymbol_eq : walkSymbol = FourHWire.walkSymbol := by
  funext code w p first fuel
  induction fuel generalizing w p first with
  | zero => rfl
  | succ fuel ih => simp only [walkSymbol, FourHWire.walkSymbol, bits_eq, ih, add_eq, lt_eq, sub_eq, decide_eq_true_eq]

private def packedSymbol (code : Code) : Read Nat := walkSymbol code 1 0 0 (code.size-1)

private theorem packedSymbol_eq : packedSymbol = FourHWire.symbol := by
  unfold packedSymbol FourHWire.symbol
  rw [walkSymbol_eq]

def symbol (code : Code) : Read Nat := fun cur =>
  if code.size ≤ 16 ∧ Symbol.small code ∧ 8*cur.bytes.size < 2^64 ∧ cur.bit < 2^64 then Symbol.read code cur
  else packedSymbol code cur

theorem symbol_eq : symbol = FourHWire.symbol := by
  funext code cur
  unfold symbol
  split
  · rename_i h; exact Symbol.read_eq _ _ h.2.1 h.2.2.1 h.2.2.2
  · rw [packedSymbol_eq]

@[csimp] private theorem symbol_packed : symbol = packedSymbol := symbol_eq.trans packedSymbol_eq.symm

def widthStep (headerCode : Code) (widths : Array Nat) : Read (Array Nat) := do
  let s ← symbol headerCode
  if lt s 16 then
    return widths.push s
  let width ← if s = 16 then liftM (m := Option) widths.back? else pure 0
  let count := (if s = 18 then 11 else 3) + (← bits (if s = 16 then 2 else if s = 17 then 3 else 7))
  guard (!lt 437 (add widths.size count))
  return widths ++ Array.replicate count width

theorem widthStep_eq : widthStep = FourHWire.widthStep := by
  unfold widthStep FourHWire.widthStep
  simp [symbol_eq, bits_eq, lt_eq, add_eq]

def readWidths (headerCode : Code) (fuel : Nat) (widths : Array Nat) : Read (Array Nat) := do
  if widths.size = 437 then return widths
  match fuel with
  | 0 => failure
  | n+1 => readWidths headerCode n (← widthStep headerCode widths)

theorem readWidths_eq : readWidths = FourHWire.readWidths := by
  funext code fuel ws
  induction fuel generalizing ws with
  | zero => rfl
  | succ fuel ih => rw [readWidths, FourHWire.readWidths]; simp only [widthStep_eq, ih]

def headerWidths (i : Nat) (widths : Array Nat) : Nat → Read (Array Nat)
  | 0 => pure widths
  | left+1 => do
    let width ← bits 3
    headerWidths (i+1) (widths.set! order[i]! width) left

theorem headerWidths_eq : headerWidths = FourHWire.headerWidths := by
  funext i ws n
  induction n generalizing i ws with
  | zero => rfl
  | succ n ih => simp only [headerWidths, FourHWire.headerWidths, bits_eq, ih]

def tables : Read (Code × Code) := do
  let count := 4 + (← bits 4)
  let widths ← headerWidths 0 (Array.replicate 19 0) count
  let headerCode ← liftM (m := Option) (Huffman.codeTable widths 7)
  let all ← readWidths headerCode 437 #[]
  let lits ← liftM (m := Option) (Huffman.codeTable (all.extract 0 400) 15)
  let dists ← liftM (m := Option) (Huffman.codeTable (all.extract 400 437) 15)
  return (lits, dists)

theorem tables_eq : tables = FourHWire.tables := by
  unfold tables FourHWire.tables
  rw [bits_eq, headerWidths_eq, readWidths_eq, Huffman.codeTable_eq]

def readSlot (table : Array (Nat × Nat)) (index : Nat) : Read Nat := do
  let (base, width) ← liftM (m := Option) table[index]?
  return add base (← bits width)

theorem readSlot_eq : readSlot = FourHWire.readSlot := by
  unfold readSlot FourHWire.readSlot
  simp only [bits_eq, add_eq]

specialize_service token from FourHWire.token using symbol_eq, readSlot_eq

def tokens (lit dist : Code) (left : Nat) (acc : List (Token Distance)) :
    Read (List (Token Distance)) := do
  if left = 0 then
    padding
    return acc.reverse
  let t ← token lit dist
  if _h : 0 < t.width ∧ t.width ≤ left then
    tokens lit dist (left - t.width) (t :: acc)
  else failure
termination_by left
decreasing_by omega

theorem tokens_eq : tokens = FourHWire.tokens := by
  funext lit dist left acc
  induction left using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    rw [tokens, FourHWire.tokens, token_eq, padding_eq]
    by_cases z : n = 0
    · simp [z]
    simp only [z, if_false]
    apply congrArg (fun f => FourHWire.token lit dist >>= f)
    funext t
    split
    · apply ih; omega
    · rfl

def readCommands (item : ByteArray) (size : Nat) : Option (List (Token Distance)) :=
  (do
    let (lit, dist) ← tables
    tokens lit dist size []).run' ⟨item, 30⟩

theorem readCommands_eq : readCommands = FourHWire.readCommands := by
  unfold readCommands FourHWire.readCommands
  rw [tables_eq, tokens_eq]

end WireReader

private def packedDecode (item : ByteArray) (physical : Nat) : Option Bytes := do
  let size ← Transport.declaredSize item
  if item.size ≤ physical ∧ physical ≤ 4000000 ∧ size ≤ min 4000000 (16 * physical) then
    let ts ← WireReader.readCommands item size
    return (← Output.execute size {} [] ts).reverse
  else none

private theorem packedDecode_eq : packedDecode = FourHWire.decode := by
  funext item physical
  simp only [packedDecode, FourHWire.decode, Transport.declaredSize_eq, WireReader.readCommands_eq, Output.execute_eq]

def decode := DecodedFrame.decode

theorem decode_eq : decode = FourHWire.decode := by
  funext item paid
  exact DecodedFrame.decode_eq item paid

@[csimp] private theorem decode_packed : decode = packedDecode := decode_eq.trans packedDecode_eq.symm

end RegScript.NanoBase.Auth
