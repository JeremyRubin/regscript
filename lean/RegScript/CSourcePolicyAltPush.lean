import RegScript.CSourcePolicyExecCursor
import RegScript.NativeStack

namespace RegScript.CSource.PolicyStack
open VM Native CellWrite MixedExec PolicyExec

private def alternate : {value : Bool // cMemoryFunction! "rs_alt_push" =
    ("_Bool rs_alt_push(Machine *m, RsSpan value) {\n    return push(m, " ++
    (if value then "1" else "0") ++ ", value);\n}")} := ⟨true, by decide +kernel⟩

/-- Keep the original span when the value aliases the workspace. -/
def push (e : Env σ) (s : State σ) (v : Operand.Borrow) : Option (State σ) :=
  (match v with
   | .cell span => (Dest.push e.p e.layout s.cells alternate.val span).bind fun (ok,next) =>
       if ok then some next else none
   | .array bs off n => BorrowedWrite.pushSpan e.p e.layout s.cells alternate.val bs ⟨some off,n⟩).map
    fun cells => {s with cells}

private theorem push_eq (e : Env σ) (s : State σ) (v : Operand.Borrow) {max budget : Nat}
    (good : Valid e s max budget) (input : v.valid s.cells.memory)
    (size : borrowLen v ≤ 520) :
    Option.Rel (Post e (s.code.unread e.program) max budget) (push e s v)
      (if s.cells.mainCount.toNat + s.cells.altCount.toNat < 1000 then
        some {view e s with alt := v.bytes s.cells.memory :: (view e s).alt} else none) := by
  obtain ⟨rc,rs,⟨free,owns⟩,res,balance,cache⟩ := good
  by_cases room : s.cells.mainCount.toNat + s.cells.altCount.toNat < 1000
  · rw [if_pos room]
    have post (cells : Dest.State σ) (store : Dest.observe e.d e.layout cells =
        (Dest.observe e.d e.layout s.cells).push true (v.bytes s.cells.memory))
        (live : Dest.Resident e.layout cells.memory) :
        Post e (s.code.unread e.program) max budget {s with cells} {view e s with alt := v.bytes s.cells.memory :: (view e s).alt} := by
      have width : (v.bytes s.cells.memory).length ≤ 520 := by rwa [← borrowLen_eq input]
      refine ⟨rfl, ⟨rc,rs,⟨_,store ▸ Store.push_valid owns true _ room width⟩,live,balance,cache⟩, ?_⟩
      simp only [view, BaseExec.machine, store, Store.push_view owns true _ room, ↓reduceIte]
    cases v with
    | cell span =>
      obtain ⟨n,ran,eq,ready⟩ := Dest.push_eq e.p e.d e.layout s.cells true span free owns res input size room
      simpa [push, alternate, ran] using Option.Rel.some (post n eq ready)
    | array bs off n =>
      obtain ⟨out,ran,eq,ready⟩ := BorrowedWrite.pushSpan_eq e.p e.d e.layout s.cells true free owns res bs
        ⟨some off,n⟩ input size room
      simpa [push, alternate, ran] using Option.Rel.some (post out eq ready)
  · rw [if_neg room]
    have cap := Dest.depth_le e.d e.layout s.cells free owns
    have full : s.cells.mainCount.toNat + s.cells.altCount.toNat = 1000 := by omega
    cases v <;> simp [push, Dest.push_full _ _ _ _ _ full, BorrowedWrite.pushSpan_full _ _ _ _ _ _ full]

def toAlt (e : Env σ) (s : State σ) (ord : Option UInt8) : Option (State σ) :=
  withOperand e.fetch e s ord fun v t => do
    let w ← pay (Charge.spanUnits e.abi (borrowLen v) 8) t.work
    push e {t with work := w} v

theorem toAlt_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (f : ExecFrame) (pc : Nat)
    (sel : UInt8) (tail : Bytes) {max budget : Nat} (good : Valid e s max budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = sel :: tail) (ordinal : ord.map UInt8.toNat = f.ordinals.head?) :
    Option.Rel (Post e tail max budget) (toAlt e s ord)
      (policy e.ctx f pc 0 [0x19,sel] (view e s)) := by
  rw [CPolicyStack.toalt_policy, ← ordinal]
  apply withOperand_eq e.fetch e s ord e.sized good wire
  intro code v bs endCode valid input value length
  have len : borrowLen v = bs.length := (borrowLen_eq input).trans (congrArg List.length value)
  rw [len, Charge.spanUnits_eq _ _ length]
  have depth : (view e s).stack.length + (view e s).alt.length =
      s.cells.mainCount.toNat + s.cells.altCount.toNat := by
    simp [view, BaseExec.machine, Store.view, Store.mainIds, Store.altIds, Dest.observe]
  rw [depth]
  by_cases room : s.cells.mainCount.toNat + s.cells.altCount.toNat < 1000
  · simp only [room, guard, if_true, pure, bind, Option.bind_some]
    apply relBind (pay_eq e {s with code} (units bs.length) valid small)
    intro w vm paid
    rw [← paid.2, ← value]
    have h := push_eq e {s with code,work := w} v paid.1 input (len ▸ length)
    rw [if_pos room] at h
    simpa only [← endCode] using h
  · simp only [room, guard, ↓reduceIte, failure, Alternative.failure, bind, Option.bind_none]
    cases debit : pay (units bs.length) s.work with
    | none => exact .none
    | some w =>
      have payLaw := pay_eq e {s with code} (units bs.length) valid small
      rw [debit] at payLaw
      cases logical : (view e {s with code}).debit (units bs.length) <;> rw [logical] at payLaw
      · cases payLaw
      · cases payLaw with
        | some paid =>
          have h := push_eq e {s with code, work := w} v paid.1 input (len ▸ length)
          rw [if_neg room] at h
          cases act : push e {s with code, work := w} v <;> rw [act] at h
          · simp only [Option.bind_some, act]; exact .none
          · cases h

theorem toAlt_span (e : Env σ) (s : State σ) (ord : Option UInt8) : KeepsSpan s (toAlt e s ord) := by
  apply keepsOperand
  intro v t
  apply keepBind
  intro w out hit
  simpa only [push, Option.map_eq_some_iff] using
    (show out.code.toSpan = t.code.toSpan from by
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit; rfl)

end RegScript.CSource.PolicyStack
