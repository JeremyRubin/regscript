import RegScript.Nano.Segments.VectorSource

namespace RegScript.NanoBase.WalkHashOps
open VM ReleaseMachine OperandFrame

theorem flatFinish (x : Option α) (k : α → Option (Unit × State)) :
    FramedPolicy.finish (x.bind k)=x.bind (fun a => FramedPolicy.finish (k a)) := by cases x <;>rfl

private theorem readInput (os : List Nat) (sel : UInt8) (rest : Bytes) (st : State) (code : st.code=sel::rest) :
    readValue false os.head? st=ReleaseMachine.source os.head? sel {st with code:=rest} := by
  change (codeByte st).bind _=_
  rw [codeByte,code];rfl

theorem readPair (os : List Nat) (a b : UInt8) (rest : Bytes) (st : State) (fit : StoreFrame.fits bs cs st)
    (continue_ : Bytes → Bytes → Op Unit) (next : Bytes → Bytes → State → Option State)
    (correct : ∀ x y u,u.code=rest → FramedPolicy.finish (continue_ x y u)=next x y u) :
    FramedPolicy.finish (((do let x ← readValue false os.head?;let y ← readValue false os.head?;continue_ x y) : Op Unit) {st with code:=a::b::rest})=
      (ReleaseMachine.source os.head? a {st with code:=b::rest}).bind (fun x =>
        (ReleaseMachine.source os.head? b {x.2 with code:=rest}).bind (fun y => next x.1 y.1 y.2)) := by
  change FramedPolicy.finish ((readValue false os.head? {st with code:=a::b::rest}).bind _)=_
  rw [flatFinish,readInput _ _ _ _ rfl]
  cases first : ReleaseMachine.source os.head? a {st with code:=b::rest} with
  | none => rfl
  | some x =>
    obtain ⟨v,t⟩ := x
    have step := (sourceResult {st with code:=b::rest} fit os.head? a v t first).2
    simp only [Option.bind_some]
    change FramedPolicy.finish ((readValue false os.head? t).bind _)=_
    rw [flatFinish,readInput os b rest t (congrArg State.code step)]
    cases second : ReleaseMachine.source os.head? b {t with code:=rest} with
    | none => rfl
    | some y =>
      obtain ⟨w,u⟩ := y
      have tfit : StoreFrame.fits bs cs {t with code:=rest} := step ▸ fit
      exact correct v w u (congrArg State.code (sourceResult {t with code:=rest} tfit os.head? b w u second).2)

theorem digestFinish (dst fuel calls blocks : Nat) (digest : Option Bytes) (st : State) :
    FramedPolicy.finish (((do debit fuel;let v ← liftM digest;hashCount calls blocks;ReleaseMachine.write dst v) : Op Unit) st)=
      digest.bind (fun v => finishHash dst v fuel calls blocks st) := by
  cases digest with
  | none => unfold debit;simp only [bind,StateT.bind];split <;> rfl
  | some v =>
    unfold debit finishHash;simp only [bind,StateT.bind,Option.bind_some]
    split <;>rfl

end RegScript.NanoBase.WalkHashOps
