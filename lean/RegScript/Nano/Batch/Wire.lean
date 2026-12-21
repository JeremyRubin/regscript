import RegScript.Nano.Batch.Frame
import RegScript.Nano.Batch.Policy
import RegScript.Nano.Batch.Schedule

namespace RegScript.NanoBase.BatchWire
open ReleaseBatch

def read (routines banks free : Nat) (bs : Bytes) : Option (ReleaseBatch.Batch × Bytes) := do
  let (r, rest) ← BatchFrame.read routines bs
  let batch ← do
    guard (BatchPolicy.check r.arities r.banks banks free)
    let schedule ← BatchSchedule.read r.arities r.payload (min 255 r.banks.length).toUInt8
    pure (ReleaseBatch.Batch.mk r.visits r.banks r.arities schedule)
  return (batch,rest)

theorem read_eq (routines banks free : Nat) (bs : Bytes) :
    read routines banks free bs = ReleaseBatch.read routines banks free bs := by
  simp only [read,ReleaseBatch.read,BatchFrame.read_eq]
  congr 1
  funext pair
  obtain ⟨r,rest⟩ := pair
  simp only [BatchSchedule.read_eq,ScheduleGrammar.saturated]
  by_cases size : 4*r.banks.length≤free <;>
    by_cases arities : r.arities.all (fun b => decide (b.toNat≤15)) <;>
    by_cases ids : r.banks.all (fun b => decide (b.toNat<banks)) <;>
    simp [Raw.decode,BatchPolicy.check_eq,size,arities,ids,guard,failure,Option.bind_assoc]

#guard (read 2 1 4 [0,9,2,0,1,0,0,0,2,42,43,1,128,1,1,99]).map (fun (b,t) =>
  (b.records,t)) == some ([⟨0,[.literal [42,43],.fromBank 0 128]⟩,⟨1,[]⟩],[99])
#guard (read 1 1 4 [0,3,1,1,0,0,1,128]).isNone

end RegScript.NanoBase.BatchWire
