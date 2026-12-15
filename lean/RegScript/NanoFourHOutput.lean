import RegScript.NanoBank
import RegScript.NanoSerialize
import RegScript.FourH

namespace RegScript.NanoBase.Auth.Output
open FourH

/-- Resolve an overlapping match against the evolving history. Branch
lanes select its byte at the same distance after each appended byte. -/
def copy (distance : Nat) : Nat → Bytes → Option Bytes
  | 0, history => some history
  | n+1, history => do
    let i := distance-1
    let b ← Bank.fetch (fun j => history[j]?) (Bank.digits (i.log2+1) i) 0
    copy distance n (b :: history)

theorem copy_eq : copy = LZ4Block.copyMatch := by
  funext distance n history
  induction n generalizing history with
  | zero => rfl
  | succ n ih =>
    simp only [copy, LZ4Block.copyMatch, Bank.fetch_eq, Bank.digits_decode _ _ Nat.lt_log2_self, ih]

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
