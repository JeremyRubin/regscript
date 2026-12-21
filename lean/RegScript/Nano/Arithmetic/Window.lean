import RegScript.Nano.Arithmetic.Sources
import RegScript.Nano.Program.Opcode

namespace RegScript.NanoBase.OperandFrame
open ReleaseMachine

private theorem readOperand (p : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat) (s : UInt8) (tail : Bytes)
    (hl : Holds p f st ord) (wire : number f p.selector=s.toNat) (code : st.code=s::tail) :
    Opcode.operand (effects ord) st =
      ((selected p f).bind (charged f {st with code:=tail})).map (fun r => ((s,r.1),r.2)) := by
  have got : codeByte st = some (s,{st with code:=tail}) := by simp [codeByte,code]
  have sel : (selected p f).bind (charged f {st with code:=tail}) = ReleaseMachine.source ord s {st with code:=tail} := by
    unfold selected; rw [wire]; exact selector_eq p f {st with code:=tail} ord (hl.sameStore (b:={st with code:=tail}) rfl rfl) s
  change ((codeByte st).bind (fun q => (ReleaseMachine.source ord q.1 q.2).bind (fun r => some ((q.1,r.1),r.2)))) = _
  rw [got,Option.bind_some,←sel]
  cases (selected p f).bind (charged f {st with code:=tail}) <;> rfl

def afterReads (l r : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat) (op sx sy : UInt8)
    (dst upper : Nat) (tail : Bytes) : Option (Unit × State) := do
  let x ← selected l f
  let y ← selected r f
  let t ← pay {st with code:=tail} x.2.toNat y.2.toNat
  Opcode.publish (effects ord) dst upper (ValueALU.reference op sx sy (rowValue f x.1) (rowValue f y.1)) t

/-- Gathering the adjacent selector bytes before reading the rows
preserves the release order of code consumption, bank debits and
upper/lower result publication, even when either source fails. -/
theorem window_eq (l r : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat) (op sx sy : UInt8)
    (dst upper : Nat) (tail : Bytes) (code : st.code=sx::sy::tail)
    (hl : Holds l f st ord) (hr : Holds r f st ord)
    (lx : number f l.selector=sx.toNat) (ry : number f r.selector=sy.toNat) :
    Opcode.stage (effects ord) op dst upper st = afterReads l r f st ord op sx sy dst upper tail := by
  rw [Opcode.stage]
  change ((Opcode.operand (effects ord) st).bind (fun x =>
    (Opcode.operand (effects ord) x.2).bind (fun y =>
      Opcode.publish (effects ord) dst upper (ValueALU.operate op x.1.1 y.1.1 x.1.2 y.1.2) y.2))) = _
  rw [readOperand _ _ _ _ _ _ hl lx code,ValueALU.operate_eq]
  cases first : selected l f with
  | none => simp [afterReads,first,bind]
  | some x =>
    simp only [Option.bind_some,charged,debit]
    by_cases xcost : x.2.toNat≤st.remaining
    · let t := {st with code:=sy::tail,remaining:=st.remaining-x.2.toNat}
      rw [if_pos xcost,Option.map_some,Option.map_some,Option.bind_some]
      have live : Holds r f t ord := hr.sameStore rfl rfl
      rw [readOperand _ _ t _ sy tail live ry rfl]
      cases second : selected r f with
      | none => simp [afterReads,first,second,bind]
      | some y =>
        unfold afterReads pay
        simp only [first,second,bind,Option.bind_some,charged,debit,xcost,if_true,t]
        by_cases ycost : y.2.toNat≤st.remaining-x.2.toNat <;>simp only [ycost,↓reduceIte,Option.map_some,Option.map_none,
          Option.bind_none,Option.bind_some] <;> rfl
    · rw [if_neg xcost]
      cases second : selected r f <;> simp [afterReads,first,second,pay,debit,xcost,bind]

end RegScript.NanoBase.OperandFrame
