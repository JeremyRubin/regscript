import RegScript.Nano.Symbolic.Guards

namespace RegScript.NanoBase.Symbolic.VerifyEqual
open Std.Tactic.BVDecide ShaMessage Frame

def compare (a b : Value) : Handler :=
  charge (VM.units (max a.length b.length)) (require (equal a b))

def execute (os : List Nat) (dst : Nat) : Handler :=
  selected os dst.toUInt8 fun a =>
  nextByte fun sel =>
    if sel = 255 then
      nextByte fun n =>
        if n.toNat < 127 then fun _ _ => .reject
        else span n.toNat fun bs => compare a (bs.map literal)
    else if sel.toNat ≥ 128 then
      span (sel.toNat - 128) fun bs => compare a (bs.map literal)
    else selected os sel (compare a)

variable {env : BVExpr.Assignment} {ctx : VM.Context}

private theorem compare_eq (a b : Value) :
    Correct env ctx (compare a b) (do
      ReleaseMachine.debit (VM.units (max (readValue env a).length (readValue env b).length))
      guard (readValue env a == readValue env b)) := by
  simp only [compare, readValue, List.length_map]
  apply charge_eq
  apply require_eq
  rw [beq_iff_eq, equal_eq]

theorem execute_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (execute os dst) (do
      let a ← ReleaseMachine.source os.head? dst.toUInt8
      let sel ← ReleaseMachine.codeByte
      let b ← if sel = 255 then do
        let n ← ReleaseMachine.codeByte
        if n.toNat < 127 then failure else ReleaseMachine.takeCode n.toNat
      else if sel.toNat ≥ 128 then ReleaseMachine.takeCode (sel.toNat - 128)
      else ReleaseMachine.source os.head? sel
      ReleaseMachine.debit (VM.units (max a.length b.length))
      guard (a == b)) := by
  unfold execute
  refine selected_eq os _ fun a => nextByte_eq fun sel => ?_
  split
  · dsimp only
    refine nextByte_eq fun n => ?_
    split
    · intro args s t _
      exact .none
    · apply span_eq
      intro bs
      simpa only [literal_eq] using
        (compare_eq (env := env) (ctx := ctx) a (bs.map literal))
  · split
    · apply span_eq
      intro bs
      simpa only [literal_eq] using
        (compare_eq (env := env) (ctx := ctx) a (bs.map literal))
    · exact selected_eq os sel (fun b => compare_eq a b)

end RegScript.NanoBase.Symbolic.VerifyEqual
