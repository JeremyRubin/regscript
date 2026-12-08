import RegScript.Wire
import RegScript.Base
import RegScript.Policy
import RegScript.Transaction

namespace RegScript.VM
open Wire (Instr)

/-- The loop ordinal is local to this invocation. All machine fields pass to
the next iteration and back to the enclosing program. -/
def repeatBody (body : Nat → Machine → Option Machine) (count : Nat) (st : Machine) :=
  (List.range count).foldlM (fun s i => body i s) st

mutual
  def execInstr (ctx : Context) (frame : ExecFrame) (instr : Instr) (st : Machine) :
      Option Machine := do
    let paid ← st.debit 1
    match instr with
    | .op offset header args =>
      if header.toNat / 16 = 11 then policy ctx frame offset (header.toNat % 16) args paid
      else base ctx frame.ordinals.head? header args paid
    | .branch sel yes no =>
      match ← paid.source frame.ordinals.head? sel with
      | [1] => execCode ctx frame yes paid
      | [] => execCode ctx frame no paid
      | _ => none
    | .loop count length body =>
      guard (count.toNat ≥ 2 && length > 0)
      let paid ← paid.debit (units length)
      repeatBody (fun i => execCode ctx (frame.enter i) body) count.toNat paid

  def execCode (ctx : Context) (frame : ExecFrame) (code : List Instr) (st : Machine) :
      Option Machine :=
    match code with
    | [] => some st
    | i :: rest => (execInstr ctx frame i st).bind (execCode ctx frame rest)
end

theorem execCode_append (ctx : Context) (frame : ExecFrame) (left right : List Instr) (s : Machine) :
    execCode ctx frame (left ++ right) s =
      (execCode ctx frame left s).bind (execCode ctx frame right) := by
  induction left generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, execCode, Option.bind_assoc]
    congr 1
    funext mid
    exact ih mid

inductive Result where
  | marker
  | normal (workLeft : Nat)
  deriving BEq, DecidableEq, Repr

def finish (st : Machine) : Option Result :=
  if st.stream.isEmpty && st.stack.isEmpty && st.alt.isEmpty then some (.normal st.work)
  else none

def evalLeaf (ctx : Context) (program stream : Bytes) (budget : Nat) : Option Result :=
  match Wire.scan program with
  | .malformed => none
  | .success => some .marker
  | .program code => (execCode ctx (ExecFrame.start program code) code { stream, work := budget }).bind finish

/-- An ordinary decoded program can only fail or exit normally. -/
theorem evalLeaf_ne_marker_of_program {program : Bytes} {code : List Instr}
    (ctx : Context) (stream : Bytes) (budget : Nat) (h : Wire.scan program = .program code) :
    evalLeaf ctx program stream budget ≠ some .marker := by
  rw [evalLeaf, h]
  cases run : execCode ctx (.start program code) code { stream, work := budget } with
  | none => simp [run]
  | some st => simp [run, finish]

end RegScript.VM

namespace RegScript.Host

inductive Result where
  | depthZero
  | register (result : VM.Result)
  deriving DecidableEq, Repr

/-- Validate one P2MR register input given the spending transaction and its spent outputs. -/
def validate (crypto : Crypto) (tx : Tx) (index : UInt32) (witness : List Bytes) :
    Option Result := do
  match ← prepare crypto tx index witness with
  | .depthZero => return .depthZero
  | .leaf ctx program stream budget =>
    return .register (← VM.evalLeaf ctx program stream budget)

end RegScript.Host
