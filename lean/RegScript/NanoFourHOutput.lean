import RegScript.Nano.FourH.History
import RegScript.Nano.Bank
import RegScript.Nano.Encoding.Serialize
import RegScript.FourH

namespace RegScript.NanoBase.Auth.Output
open FourH

/-- Resolve an overlapping match against the evolving history. Branch
lanes select its byte at the same distance after each appended byte. -/
private def packedCopy (distance : Nat) : Nat → Bytes → Option Bytes
  | 0, history => some history
  | n+1, history => do
    let i := distance-1
    let b ← Bank.fetch (fun j => history[j]?) (Bank.digits (i.log2+1) i) 0
    packedCopy distance n (b :: history)

private theorem packedCopy_eq : packedCopy = LZ4Block.copyMatch := by
  funext distance n history
  induction n generalizing history with
  | zero => rfl
  | succ n ih =>
    simp only [packedCopy, LZ4Block.copyMatch, Bank.fetch_eq, Bank.digits_decode _ _ Nat.lt_log2_self, ih]

def copy (distance n : Nat) (out : Bytes) : Option Bytes :=
  let c := out.length+n
  if c < 2^64 ∧ distance-1 < 2^64 then History.scalarCopy c distance n out
  else packedCopy distance n out

theorem copy_eq : copy = LZ4Block.copyMatch := by
  funext d n xs
  change (if xs.length+n < 2^64 ∧ d-1 < 2^64 then _ else _) = _
  split
  · rename_i h; exact History.scalarCopy_eq _ _ _ _ (Nat.le_refl _) h.1 h.2
  · rw [packedCopy_eq]

@[csimp] private theorem copy_packed : copy = packedCopy := copy_eq.trans packedCopy_eq.symm

def emit (cap : Nat) (out : Bytes) : Token Nat → Option Bytes
  | .literal byte => if natLt out.length cap then some (byte :: out) else none
  | .copy len d =>
    if !natLt len 3 && !natLt 65538 len && natLt 0 d && !natLt out.length d &&
        !natLt cap (out.length+len) then copy d len out else none

theorem emit_eq : emit = FourH.emit := by
  funext cap out t
  cases t <;> simp [emit, FourH.emit, natLt_eq, copy_eq, and_assoc]

def execute (cap : Nat) (r : Recent) (out : Bytes) : List (Token Distance) → Option Bytes
  | [] => if out.length = cap then some out else none
  | t :: tail => do
    let (plain, next) := unpack r t
    execute cap next (← emit cap out plain) tail

theorem execute_eq : execute = FourH.execute := by
  funext cap r out ts
  induction ts generalizing r out with
  | nil => rfl
  | cons t ts ih => simp only [execute, FourH.execute, emit_eq, ih]

end RegScript.NanoBase.Auth.Output
