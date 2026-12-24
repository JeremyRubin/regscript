import RegScript.BankStorage
import RegScript.OperandPrograms
import RegScript.CSource.Value.Cache
import RegScript.ReleaseWords
import RegScript.Wire

/-! Declared RegScript machine. A bank list is ordered oldest to newest;
a bank read can debit work before the next opcode operand is evaluated. -/
namespace RegScript.ReleaseMachine
open VM
open ReleaseWords (Step)

/-- Named and explicit curves may have different callback implementations. -/
structure Host where
  context : VM.Context
  /-- The complete decoded leaf, shared by main and all callees. -/
  program : Bytes
  domain : Nat → Bytes → Bool := VM.validDomain
  schnorr : VM.Domain → Bytes → Bytes → Bytes → Option Bool

structure Bank where
  shape : BankStorage.Shape
  values : List Bytes := []
  deriving Repr, DecidableEq

structure State where
  registers : Register → Bytes := fun _ => []
  banks : List Bank := []
  ages : List Nat := []
  stream : Bytes := []
  code : Bytes := []
  remaining : Nat := 0
  dispatched : Nat := 0
  hashCalls : Nat := 0
  hashBlocks : Nat := 0
  cache : CSource.Sighash.Cache := ⟨0, 0, fun _ => ⟨List.replicate 32 0, by simp⟩⟩
  curve : Domain := .named 1

def State.site (s : State) : Nat := s.cache.site.toNat

abbrev Op (α : Type) := Step State α

def debit (n : Nat) : Op Unit := fun s =>
  if n ≤ s.remaining then some ((), {s with remaining := s.remaining - n}) else none

def takeCode (n : Nat) : Op Bytes := fun s => do
  let (bs, rest) ← Wire.span n s.code
  return (bs, {s with code := rest})

def takeStream (n : Nat) : Op Bytes := fun s => do
  let (bs, rest) ← Wire.span n s.stream
  return (bs, {s with stream := rest})

def codeByte : Op UInt8 := fun s => do
  let b::rest := s.code | none
  return (b, {s with code := rest})

def compactCode : Op UInt64 := fun s => do
  let (x, rest) ← readCompact s.code
  return (x.toUInt64, {s with code := rest})

def compactStream : Op UInt64 := fun s => do
  let (x, rest) ← readCompact s.stream
  return (x.toUInt64, {s with stream := rest})

def bank (id : Nat) : Op Bank := fun s => do return (← s.banks[id]?, s)

def bankCount (id : Nat) : Op Nat := do return (← bank id).values.length

def getCurve : Op Domain := do return (← get).curve
def setCurve (d : Domain) : Op Unit := modify fun s => {s with curve := d}
def getCache : Op CSource.Sighash.Cache := do return (← get).cache
def changeCache (f : CSource.Sighash.Cache → CSource.Sighash.Cache) : Op Unit :=
  modify fun s => {s with cache := f s.cache}

def setBank (id : Nat) (b : Bank) : Op Unit := modify fun s =>
  {s with banks := s.banks.set id b}

def push (id : Nat) (overwrite : Bool) (v : Bytes) : Op Unit := do
  let b ← bank id
  let values ← liftM (BankStorage.push b.shape overwrite v b.values)
  setBank id {b with values}

def pop (id : Nat) (oldest : Bool) : Op Bytes := do
  let b ← bank id
  let (v, values) ← liftM (BankStorage.pop b.values oldest)
  setBank id {b with values}
  return v

def peek (id age : Nat) : Op Bytes := do
  let b ← bank id
  liftM (BankStorage.peek b.values age)

def readBank (id age : Nat) : Op Bytes := do
  let v ← peek id age
  debit (units v.length)
  return v

def source (ord : Option Nat) (selector : UInt8) : Op Bytes := do
  let i := selector.toNat
  if reg : i < 15 then return (← get).registers ⟨i,reg⟩
  if 16 ≤ i ∧ i < 32 then return [(i-16).toUInt8]
  if 32 ≤ i ∧ i < 48 then return List.replicate (RestrictedC.zeroLength i) 0
  if i = 48 then return [(← liftM ord).toUInt8]
  guard (64 ≤ i ∧ i < 128)
  let id := (i-64)/8
  let mode := i%8
  if mode ≤ 5 then peek id mode
  else
    let ordinal ← liftM ord
    let b ← bank id
    guard (ordinal < b.values.length)
    peek id (if mode = 6 then ordinal else b.values.length-1-ordinal)

def write (dst : Nat) (v : Bytes) : Op Unit := do
  if dst = 15 then push 0 false v
  else
    guard (dst < 15 ∧ v.length ≤ 520)
    modify fun s => {s with registers := fun r => if r.val = dst then v else s.registers r}

def effects (ord : Option Nat) : ReleaseWords.Effects State where
  codeByte := codeByte
  compactStream := compactStream
  takeStream := takeStream
  source := source ord
  debit := debit
  write := write

/-- Plural segment selectors consume a suffix in oldest-to-newest order
without changing any of its slots before the instruction reads it. -/
def appendSegment (ord : Option Nat) (parts : List Bytes) (sel : UInt8) : Op (List Bytes) := do
  let i := sel.toNat
  if 128 ≤ i ∧ i < 192 then
    let n := i - 127
    let b ← bank 0
    guard (n ≤ b.values.length ∧ parts.length + n ≤ 64)
    let offset := b.values.length - n
    setBank 0 {b with values := b.values.take offset}
    return parts ++ b.values.drop offset
  else
    guard (parts.length < 64)
    return parts ++ [← source ord sel]

def segmentList (ord : Option Nat) (count : Nat) : Op (List Bytes) := do
  guard (count ≤ 64)
  debit (units count)
  let parts ← (List.range count).foldlM (init := []) fun parts _ => do
    let sel ← codeByte
    appendSegment ord parts sel
  debit (units parts.length)
  return parts

def segments (ord : Option Nat) : Op (List Bytes) := do
  segmentList ord (← codeByte).toNat

end RegScript.ReleaseMachine
