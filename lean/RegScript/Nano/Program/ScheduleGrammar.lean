import RegScript.Nano.Encoding.Bytes
import RegScript.ReleaseBatch.Progress
import RegScript.Nano.Encoding.Uleb
import RegScript.Nano.Bank

namespace RegScript.NanoBase.ScheduleGrammar
open ReleaseBatch

/-- Select the argument count by the one-byte routine ID. A literal may
include ff. Only the next ID position can terminate a batch. -/
def record (arities : Bytes) (count : Nat) (id : UInt8) (bs : Bytes) : Option (Call × Bytes) := do
  let n ← Bank.indexed arities id.toNat
  let (args, rest) ← readArgs count n.toNat bs Uleb.u32
  return (⟨id.toNat, args⟩, rest)

theorem record_eq (arities : Bytes) (count : Nat) (id : UInt8) (bs : Bytes) :
    record arities count id bs = ReleaseBatch.record arities count (id :: bs) := by
  simp only [record, ReleaseBatch.record, Bank.indexed_eq, Uleb.u32_eq]

def records (arities : Bytes) (count : Nat) (marker : Nat → Bool) :
    Nat → Bytes → Option (Result (List Call))
  | _, [] | 0, _::_ => none
  | fuel+1, id::bs => do
    if byteEq id 255 then return .parsed [] bs
    let (call, next) ← record arities count id bs
    if marker call.id then return .marker
    return prepend call (← records arities count marker fuel next)

theorem records_eq (arities : Bytes) (count : Nat) (marker : Nat → Bool) (fuel : Nat) (wire : Bytes) :
    records arities count marker fuel wire = ReleaseBatch.records arities count marker fuel wire := by
  induction fuel generalizing wire with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons id bs =>
      simp only [records, ReleaseBatch.records, byteEq_eq, beq_iff_eq, record_eq, ih]

def read (arities banks : Bytes) (marker : Nat → Bool) (wire : Bytes) :=
  records arities banks.length marker wire.length wire >>= finish arities banks

theorem read_eq (arities banks : Bytes) (marker : Nat → Bool) (wire : Bytes) :
    read arities banks marker wire = ReleaseBatch.read arities banks marker wire := by
  rw [read, records_eq]; rfl

#guard match read [2,0] [0] (fun _ => false) [0,0,2,42,255,1,128,1,1,255,99] with
  | some (.parsed b [99]) => b.records == [⟨0,[.literal [42,255], .fromBank 1 128]⟩, ⟨1,[]⟩]
  | _ => false
#guard match read [0] [] (fun _ => true) [0] with
  | some .marker => true
  | _ => false
#guard (read [1] [0] (fun _ => true) [0,1,128]).isNone
#guard (read [0] [] (fun _ => false) [255]).isNone

end RegScript.NanoBase.ScheduleGrammar
