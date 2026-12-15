import RegScript.NanoProgramFrame
import RegScript.NanoCandidateProbe
import RegScript.NanoUlebSelect

namespace RegScript.NanoBase.ControlBranch
open CandidateProbe

/-- A bounded word jump omits destinations above its public capacity.
Bits remain in the live machine frame between physical opcode arms. -/
inductive Plan (m : Nat) where
  | action (body : Body m)
  | seq (a b : Plan m)
  | branch (pin : Fin m) (yes no : Plan m)
  | uleb (pins : UlebSelect.BytePins m) (available cap : Nat) (next : Nat → Nat → Plan m)
  | counted (last : Fin 8 → Fin m) (step : Plan m)
  | word {w : Nat} (pins : Fin w → Fin m) (cap : Nat) (next : Nat → Plan m)

def lower : Plan m → Body m
  | .action b => b
  | .seq a b => (lower a).seq (lower b)
  | .branch i a b => .branch i (lower a) (lower b)
  | .uleb pins available cap k => UlebSelect.compile pins (min available 5) (min cap (2^32-1)) true
      (fun x w => lower (k x w)) 5
  | .counted p step =>
    let one := lower step
    select (byteBits p) 0 (fun last => .repeatN (last+1) one)
  | .word p cap k => ProgramFrame.choose p cap (fun v => lower (k v)) _ 0 (Nat.le_refl _)

private def inputBytes (p : UlebSelect.BytePins m) (n : Nat) (f : Frame m) := List.ofFn (fun i : Fin n => octet f (p i.val))

private theorem bytes_ok (p : UlebSelect.BytePins m) (n : Nat) (f : Frame m) :
    UlebSelect.Encoded p f (inputBytes p n f) := by
  intro j hj i
  simp only [inputBytes,List.getElem_ofFn]
  exact (octet_at _ _ i).symm

def eval : Plan m → Frame m → Option (Frame m)
  | .action b, f => run b f
  | .seq a b, f => (eval a f).bind (eval b)
  | .branch i a b, f => if f i then eval a f else eval b f
  | .uleb p avail cap k, f => (UlebSelect.bounded (inputBytes p (min avail 5) f) cap).bind (fun v => eval (k v.1 v.2) f)
  | .counted p step, f => ((octet f p).toNat+1).foldM (fun _ _ s => eval step s) f
  | .word p cap k, f =>
    let v := (bits (fun i => f (p i))).toNat
    if v≤cap then eval (k v) f else none

theorem correct (p : Plan m) (f : Frame m) : run (lower p) f = eval p f := by
  induction p generalizing f with
  | action a => rfl
  | seq a b ha hb => simp only [lower,run,ha,eval]; congr 1; funext; apply hb
  | branch i a b ha hb => cases h : f i <;> simp [lower,eval,run,h,ha,hb]
  | uleb p avail cap k ih =>
    let bs := inputBytes p (min avail 5) f
    have size : bs.length=min avail 5 := List.length_ofFn
    rw [lower,←size,UlebSelect.bounded_eq _ _ _ _ _ (bytes_ok p _ f),eval]
    cases UlebSelect.bounded bs cap with
    | none => rfl
    | some v => exact ih v.1 v.2 f
  | counted p step ih =>
    rw [lower,select_byte p f (octet f p) (fun i => (octet_at _ _ i).symm),run,eval]
    congr 1
    funext _ _ st; exact ih st
  | word pins cap next ih =>
    let v := bits (fun i => f (pins i))
    have enc (i) : f (pins i)=v.toNat.testBit i.val := (bits_at (fun j => f (pins j)) i).symm
    rw [lower,ProgramFrame.choose_eq _ _ _ _ _ _ _ _ enc,Nat.mod_eq_of_lt v.isLt,Nat.zero_add]
    simp only [eval]
    split <;> first | apply ih | rfl

end RegScript.NanoBase.ControlBranch
