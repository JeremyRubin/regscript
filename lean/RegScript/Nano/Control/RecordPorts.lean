import RegScript.Nano.Control.LocalRecord

namespace RegScript.NanoBase.RecordPorts
open UlebSelect ReleaseControl ProgramTokens PolicyShape

abbrev inputs := BatchRecord.raw
abbrev width (n : Nat) := inputs n + row n
def src (n : Nat) := Product.left (inputs n) (row n)
def result (n : Nat) := Product.right (inputs n) (row n)

abbrev data := BatchRecord.data
def input (d : Directory) (mode : Option Nat) (bs : Bytes) :=
  Product.pack (data d mode bs) (fun _ : Fin (row bs.length) => false)

private def emit (n : Nat) (s : Shape) : Body (width n) := (result n).link (Product.constant (encode n (some s)))

/-- The enclosing scanner checks nesting. Token width itself depends
only on the raw bytes, the selected window and the directory. -/
def body (n pc len : Nat) : Body (width n) :=
  LocalRecord.body (BatchRecord.ports n pc (src n)) (min len (n-pc)) (emit n)

def output (n : Nat) := (result n).get

theorem body_eq (d : Directory) (mode : Option Nat) (bs : Bytes) (pc len loops : Nat) (valid : BatchPolicy.Valid d) :
    (run (body bs.length pc len) (input d mode bs)).map (output bs.length) =
      (LocalRecord.geometry (source d mode bs pc len loops)).map (fun g => encode bs.length (some g)) := by
  have bits : (src bs.length).get (input d mode bs) = data d mode bs := by simp [input,src]
  have go := LocalRecord.body_eq (BatchRecord.ports bs.length pc (src bs.length)) bs pc len loops d mode
    (input d mode bs) (emit bs.length) (BatchRecord.encoded d mode bs pc len _ _ bits)
    (BatchRecord.ready d mode bs pc _ _ bits valid)
  rw [body,← show ((bs.drop pc).take len).length=min len (bs.length-pc) by simp,go]
  cases g : LocalRecord.geometry (source d mode bs pc len loops) with
  | none => rfl
  | some sh => simp [emit,output,Layout.link_eq]

end RegScript.NanoBase.RecordPorts
