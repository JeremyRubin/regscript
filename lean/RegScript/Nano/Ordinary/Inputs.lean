import RegScript.Nano.Ordinary.Release
import RegScript.Nano.Arithmetic.Window

namespace RegScript.NanoBase.OrdinaryRow
open OperandFrame ReleaseMachine

private theorem fetched (p : OperandFrame.Inputs n cs) (f : Frame n) (st : State) (ords : List Nat) (tag : UInt8)
    (tail : Bytes) (holds : Holds p f st ords.head?) (wire : number f p.selector=tag.toNat) (code : st.code=tag::tail) :
    input false ords st = (selected p f).bind (charged f {st with code:=tail}) := by
  have first : codeByte st = some (tag,{st with code:=tail}) := by simp [codeByte,code]
  change (codeByte st).bind (fun q => ReleaseMachine.source ords.head? q.1 q.2)=_
  rw [first,Option.bind_some]
  unfold selected;rw [wire];exact (selector_eq _ _ _ _ (holds.sameStore (b:={st with code:=tail}) rfl rfl) _).symm

/-- Gather source transfers before charging the row circuit. A unary
instruction leaves the second selector entirely unread. -/
def afterInputs (op : Op) (l r : OperandFrame.Inputs n cs) (f : Frame n) (st : State) (dst : Nat) (tail : Bytes) := do
  let x ← selected l f
  let y ← if binary op then selected r f else pure (constant [],0)
  let t ← pay {st with code:=tail} x.2.toNat y.2.toNat
  publish op dst (rowValue f x.1) (if binary op then rowValue f y.1 else []) t

theorem afterInputs_eq (op : Op) (l r : OperandFrame.Inputs n cs) (f : Frame n) (st : State) (ords : List Nat) (dst : Nat)
    (x y : UInt8) (tail : Bytes) (hl : Holds l f st ords.head?) (hr : Holds r f st ords.head?)
    (lx : number f l.selector=x.toNat) (ry : binary op=true → number f r.selector=y.toNat)
    (code : st.code=x::(if binary op then y::tail else tail)) :
    afterInputs op l r f st dst tail = release op ords dst st := by
  by_cases pair : binary op=true
  · have start := fetched l f st ords x (y::tail) hl lx (by simpa only [pair,if_true] using code)
    simp only [release,pair,if_true,bind,StateT.bind,start]
    unfold afterInputs
    simp only [pair,if_true,bind]
    cases left : selected l f with
    | none => rfl
    | some v =>
      simp only [Option.bind_some,charged,debit]
      by_cases fits : v.2.toNat≤st.remaining
      · rw [if_pos fits,Option.map_some,Option.bind_some]
        let t := {st with code:=y::tail,remaining:=st.remaining-v.2.toNat}
        rw [fetched r f t ords y tail (hr.sameStore rfl rfl) (ry pair) rfl]
        cases z : selected r f with
        | none => rfl
        | some q =>
          simp only [Option.bind_some,charged,pay,debit,fits,if_true,t,bind]
          by_cases enough : q.2.toNat≤st.remaining-v.2.toNat <;>
            simp only [enough,↓reduceIte,Option.bind_some,Option.bind_none,Option.map_some,Option.map_none] <;> rfl
      · rw [if_neg fits]
        cases selected r f <;> simp [pay,debit,fits,bind]
  · have start := fetched l f st ords x tail hl lx (by simpa [pair] using code)
    simp only [release,if_neg pair,bind,StateT.bind,start]
    unfold afterInputs
    simp only [pair,bind]
    cases selected l f with
    | none => rfl
    | some v =>
      simp only [charged,pay,debit,Option.bind_some,bind]
      by_cases h : v.2.toNat≤st.remaining <;> simp [h] <;> rfl

end RegScript.NanoBase.OrdinaryRow
