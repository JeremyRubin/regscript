import RegScript.Nano.Hashing.HashSources

namespace RegScript.NanoBase.WalkHashOps
open VM ReleaseMachine OperandFrame

def chainInput (host : Host) (os : List Nat) (dst : Nat) (stop packed : UInt8)
    (state start : Bytes) (st : State) :=
  let aw := 1+packed.toNat/32
  let n := 1+packed.toNat%32
  let first := unsigned start
  let rounds := stop.toNat-first
  if start.length≤8 ∧ first≤stop.toNat ∧ state.length=n then
    (WalkSegments.limited os.head? (1024-aw-n) st).bind fun q =>
      if q.1.length≤62 then
        (BaseMode.chain host.context q.1.flatten aw n first rounds state).bind fun v =>
          finishHash dst v (Compute.chain q.1.flatten.length q.1.length aw n rounds)
            rounds (rounds*Compute.blocks (q.1.flatten.length+aw+n)) q.2
      else none
  else none

private def chainTail (host : Host) (os : List Nat) (dst : Nat) (state start : Bytes) : Op Unit := do
  let stop := (← codeByte).toNat
  let packed := (← codeByte).toNat
  guard (start.length≤8)
  let parts ← ReleaseMachine.segments os.head?
  let pre := parts.flatten
  let aw := 1+packed/32
  let n := 1+packed%32
  let first := unsigned start
  guard (parts.length≤62 ∧ pre.length+aw+n≤1024 ∧ state.length=n ∧ first≤stop)
  let rounds := stop-first
  debit (Compute.chain pre.length parts.length aw n rounds)
  let v ← liftM (CSource.ReleaseHashRounds.chain false host.context parts aw n first stop state)
  hashCount rounds (rounds*blocks (pre.length+aw+n))
  ReleaseMachine.write dst v

set_option linter.unusedSimpArgs false in
private theorem chainTail_eq (host : Host) (os : List Nat) (dst : Nat) (x start : Bytes) (stop packed count : UInt8)
    (tags : Bytes) (st : State) (code : st.code=stop::packed::count::tags) :
    FramedPolicy.finish (chainTail host os dst x start st)=chainInput host os dst stop packed x start {st with code:=count::tags} := by
  let aw := 1+packed.toNat/32
  let n := 1+packed.toNat%32
  let first := unsigned start
  let rounds := stop.toNat-first
  let u := {st with code:=count::tags}
  have awFit : aw≤8 := by have := packed.toNat_lt;dsimp [aw];omega
  have nFit : n≤32 := by dsimp [n];omega
  simp only [chainTail,chainInput,WalkSegments.limited,StateT.bind,bind,pure,codeByte,code,Option.bind_some,guard]
  by_cases bytes : start.length≤8
  · simp only [bytes,if_true,true_and,StateT.pure,bind,pure,Option.bind_some]
    change FramedPolicy.finish ((ReleaseMachine.segments os.head? u).bind _)=if first≤stop.toNat ∧ x.length=n then
      ((ReleaseMachine.segments os.head? u).bind _).bind _ else none
    cases read : ReleaseMachine.segments os.head? u with
    | none => split <;>rfl
    | some q =>
      obtain ⟨ps,t⟩ := q
      simp only [Option.bind_some]
      let pre := ps.flatten
      let gathered : Prop := pre.length+aw+n≤1024
      have lim : pre.length≤1024-aw-n ↔ gathered := by dsimp [gathered];omega
      by_cases fit : ps.length≤62 ∧ gathered ∧ x.length=n ∧ first≤stop.toNat
      · have cap := fit.2.1
        have allowed := lim.mpr cap
        have n_ := fit.2.2.1
        have order := fit.2.2.2
        have result : CSource.ReleaseHashRounds.chain false host.context ps aw n first stop.toNat x=
            BaseMode.chain host.context pre aw n first rounds x := by
          simp only [CSource.ReleaseHashRounds.chain,guard,
            if_pos (show 1≤aw ∧ aw≤8 ∧ first≤stop.toNat ∧ stop.toNat≤255 from
              ⟨by dsimp [aw];omega,awFit,order,by have := stop.toNat_lt;omega⟩),pure_bind,Bool.false_eq_true,if_false];rfl
        have ready : first≤stop.toNat ∧ x.length=n := ⟨order,n_⟩
        have full := fit
        dsimp only [gathered,pre,aw,n,first] at full
        have enough := allowed
        dsimp only [pre,aw,n] at enough
        simp only [if_pos full,if_pos ready,if_pos enough,if_pos fit.1,Option.bind_some,StateT.pure,pure,bind]
        rw [←result]
        exact digestFinish dst _ _ _ _ t
      · have reject : ¬(ps.length≤62 ∧ pre.length+aw+n≤1024 ∧ x.length=n ∧ first≤stop.toNat) := fit
        rw [if_neg reject]
        by_cases ready : first≤stop.toNat ∧ x.length=n
        · rw [if_pos ready]
          by_cases cap : pre.length≤1024-aw-n
          · have tooMany : ¬ps.length≤62 := fun h => fit ⟨h,lim.mp cap,ready.2,ready.1⟩
            rw [if_pos cap,Option.bind_some,if_neg tooMany];rfl
          · rw [if_neg cap];rfl
        · rw [if_neg ready];rfl
  · simp only [if_neg bytes,bytes,false_and,if_false];rfl

theorem chainSource (host : Host) (os : List Nat) (off : Nat) (h a b stop packed count : UInt8) (tags : Bytes) (st : State)
    (family : h.toNat/16=14) (fit : StoreFrame.fits bs cs st) :
    ordinary host os off h (a::b::stop::packed::count::tags) st=
      (ReleaseMachine.source os.head? a {st with code:=b::stop::packed::count::tags}).bind fun x =>
        (ReleaseMachine.source os.head? b {x.2 with code:=stop::packed::count::tags}).bind fun y =>
          chainInput host os (h.toNat%16) stop packed x.1 y.1 {y.2 with code:=count::tags} := by
  have kind : (ReleaseMachine.family h).val=14 := family
  have op : execute host os off h=ReleaseMachine.chain false Compute.chain host os.head? (h.toNat%16) := by
    simp [execute,kind,CSource.BaseExec.wire,baseTarget,CSource.HashExec.wire]
  rw [ReleaseMachine.ordinary,op]
  exact readPair os a b (stop::packed::count::tags) st fit (chainTail host os (h.toNat%16)) _ (fun x y u => chainTail_eq host os _ x y stop packed count tags u)

end RegScript.NanoBase.WalkHashOps
