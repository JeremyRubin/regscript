import RegScript.CSourceReleaseReaders
import RegScript.CSourceReleaseSegments

namespace RegScript.CSource.ReleaseEffects
open VM ReleaseMachine

def words (ord : Option Nat) : ReleaseWords.Effects State where
  codeByte := ReleaseReaders.codeByte
  compactStream := ReleaseReaders.compactStream
  takeStream := ReleaseReaders.takeStream
  source := MemoryServices.source ord
  debit := ReleaseMachine.debit
  write := MemoryServices.write

theorem words_eq (ord : Option Nat) : words ord = ReleaseMachine.effects ord := by
  have src : MemoryServices.source ord = ReleaseMachine.source ord := funext (MemoryServices.source_eq ord)
  have put : MemoryServices.write = ReleaseMachine.write := funext fun dst => funext (MemoryServices.write_eq dst)
  simp [words, ReleaseMachine.effects, ReleaseReaders.codeByte_eq, ReleaseReaders.compactStream_eq,
    show ReleaseReaders.takeStream = ReleaseMachine.takeStream from funext ReleaseReaders.takeStream_eq, src, put]

def choose (fromC : Bool) (ord : Option Nat) : ReleaseWords.Effects State :=
  if fromC then words ord else ReleaseMachine.effects ord

@[simp] theorem choose_eq (fromC : Bool) (ord : Option Nat) : choose fromC ord = ReleaseMachine.effects ord := by
  cases fromC <;> simp [choose, words_eq]

def operand (fromC : Bool) (ord : Option Nat) : Op Bytes :=
  if fromC then MemoryServices.operand (words ord) else ReleaseWords.operand (effects ord)

@[simp] theorem operand_eq (fromC : Bool) (ord : Option Nat) :
    operand fromC ord = ReleaseWords.operand (effects ord) := by
  simp [operand, MemoryServices.operand_eq, words_eq]

def takeCode (fromC : Bool) (n : Nat) : Op Bytes :=
  if fromC then ReleaseReaders.takeCode n else ReleaseMachine.takeCode n

@[simp] theorem takeCode_eq (fromC : Bool) (n : Nat) : takeCode fromC n = ReleaseMachine.takeCode n := by
  cases fromC <;> simp [takeCode, ReleaseReaders.takeCode_eq]

def compactCode (fromC : Bool) : Op UInt64 :=
  if fromC then ReleaseReaders.compactCode else ReleaseMachine.compactCode

@[simp] theorem compactCode_eq (fromC : Bool) : compactCode fromC = ReleaseMachine.compactCode := by
  cases fromC <;> simp [compactCode, ReleaseReaders.compactCode_eq]

def segmentList (fromC : Bool) (ord : Option Nat) (count : Nat) : Op (List Bytes) :=
  if fromC then MemoryServices.segmentList ord count else ReleaseMachine.segmentList ord count

@[simp] theorem segmentList_eq (fromC : Bool) (ord : Option Nat) (count : Nat) :
    segmentList fromC ord count = ReleaseMachine.segmentList ord count := by
  cases fromC <;> simp [segmentList, MemoryServices.segmentList_eq]

def segments (fromC : Bool) (ord : Option Nat) : Op (List Bytes) :=
  if fromC then MemoryServices.segments ord else ReleaseMachine.segments ord

@[simp] theorem segments_eq (fromC : Bool) (ord : Option Nat) : segments fromC ord = ReleaseMachine.segments ord := by
  cases fromC <;> simp [segments, MemoryServices.segments_eq]

/-- A funded C receipt stores spent and remaining in uint32_t. Under the
pooled entry bound its exact charged balance projects to the release state.
An unfunded debit fails before a counter is written. -/
def projectedDebit (w : Charge.Work) (n : Nat) (s : State) : Option (Unit × State) := do
  let (ok,next) ← Charge.debit n w
  guard ok
  return ((),{s with remaining := next.remaining.toNat})

theorem debit_eq (w : Charge.Work) (n : Nat) (s : State)
    (balance : s.remaining = w.remaining.toNat) (fits : w.spent.toNat+w.remaining.toNat < 2^32) :
    projectedDebit w n s = ReleaseMachine.debit n s := by
  by_cases funded : n ≤ w.remaining.toNat
  · obtain ⟨paid, h, _, remaining⟩ := Charge.debit_accounting w n fits funded
    simp [projectedDebit, h, ReleaseMachine.debit, balance, funded, remaining, guard]
  · have high : n > w.remaining.toNat := by omega
    simp [projectedDebit, Charge.debit_eq, high, ReleaseMachine.debit, balance, funded, guard, failure]

end RegScript.CSource.ReleaseEffects
