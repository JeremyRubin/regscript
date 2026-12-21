import RegScript.Nano.Operand.Pair
import RegScript.Nano.Operand.ReadProof

namespace RegScript.NanoBase.OperandFrame
open ReleaseMachine

theorem Holds.sameStore {p : Inputs n cells} {f : Frame n} {a b : State} {o : Option Nat}
    (ok : Holds p f a o) (reg : a.registers=b.registers) (banks : a.banks=b.banks) : Holds p f b o where
  register i := (ok.register i).trans (congrFun reg i)
  ordinal := ok.ordinal
  installed i := (ok.installed i).trans (congrArg (fun bs : List Bank => (bs[i.val]?).isSome) banks)
  count i k e := ok.count i k (banks ▸ e)
  room i k e := ok.room i k (banks ▸ e)
  occupied i k e := ok.occupied i k (banks ▸ e)
  payload i k e := ok.payload i k (banks ▸ e)

def pay (st : State) (x y : Nat) : Option State := do
  let (_,t) ← debit x st
  let (_,u) ← debit y t
  return u

/-- Reading the two rows from the same physical store is valid even
when the first read charges work. The release debit can change the
remaining budget only. Each debit is applied in instruction order. -/
theorem sources_release (l r : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat)
    (sx sy : UInt8) (hl : Holds l f st ord) (hr : Holds r f st ord)
    (lx : number f l.selector=sx.toNat) (ry : number f r.selector=sy.toNat) :
    (do let x ← selected l f
        let y ← selected r f
        let after_ ← pay st x.2.toNat y.2.toNat
        return ((rowValue f x.1,rowValue f y.1),after_)) =
    (do let (x,t) ← ReleaseMachine.source ord sx st
        let (y,u) ← ReleaseMachine.source ord sy t
        return ((x,y),u)) := by
  have left : (selected l f).bind (charged f st) = ReleaseMachine.source ord sx st := by
    unfold selected; rw [lx]; exact selector_eq _ _ _ _ hl _
  rw [←left]
  cases first : selected l f with
  | none => rfl
  | some x =>
    cases e : debit x.2.toNat st with
    | none =>
      cases selected r f <;> simp [charged,pay,bind,e]
    | some q =>
      obtain ⟨_,t⟩ := q
      have moved : st.registers=t.registers ∧ st.banks=t.banks := by
        unfold debit at e
        split at e
        · cases e; exact ⟨rfl,rfl⟩
        · contradiction
      have right : (selected r f).bind (charged f t) = ReleaseMachine.source ord sy t := by
        unfold selected; rw [ry]; exact selector_eq _ _ _ _ (hr.sameStore moved.1 moved.2) _
      simp only [Option.bind_some,charged,e,Option.map_some,bind]
      rw [←right]
      cases second : selected r f with
      | none => rfl
      | some y =>
        simp only [Option.bind_some,charged,pay,bind,e]
        cases debit y.2.toNat t <;> rfl

end RegScript.NanoBase.OperandFrame
