import RegScript.Nano.Transaction.Framed
import RegScript.Nano.Mounted.Row

namespace RegScript.NanoBase.WalkTransaction
open ReleaseMachine OperandFrame

/-- A successful imported SIGHASH consumes one flag and may write a
32-byte register or push bank zero. The stream and curve survive. -/
theorem signatureResult (tx : RegScript.Host.Tx) (id : UInt32) (leaf : Bytes) (ann : Option Bytes)
    (host : ReleaseMachine.Host) (real : ∀ site flag,host.context.sighash site flag=RegScript.Host.sighash Hash.sha256 tx id leaf ann site flag)
    (ord : Option Nat) (pc dst : Nat) (flag : UInt8) (st : State) (v : Unit × State) (bs cs : Nat)
    (fit : StoreFrame.fits bs cs st) (room : st.remaining<2^32)
    (ran : sigHash true host ord pc dst {st with code:=[flag]}=some v) :
    v.2.code=[] ∧ v.2.remaining<2^32 ∧ StoreFrame.fits bs cs v.2 ∧ v.2.stream=st.stream ∧
      v.2.curve=st.curve ∧ v.2.ages=st.ages := by
  rw [source_opcode host ord pc dst _ tx id leaf ann real] at ran
  by_cases enough : 25≤st.remaining
  · simp only [guard,enough,if_true,bind,Option.bind_some,pure,Option.bind_eq_some_iff] at ran
    obtain ⟨_,_,⟨_,next⟩,done_,same⟩ := ran
    cases same
    unfold writeResult at done_
    simp only [bind,Option.bind_eq_some_iff] at done_
    obtain ⟨⟨digest,cache⟩,_,⟨u,t⟩,wrote,eq⟩ := done_
    cases u;cases eq
    have fields := MountedTrace.writeFields _ _ _ t wrote
    let debited := {st with code:=[],remaining:=st.remaining-25,cache}
    have fits := StoreFrame.after_write_fits bs cs dst debited t digest.val fit wrote
    have code := congrArg State.code fields
    have stream := congrArg State.stream fields
    have curve := congrArg State.curve fields
    have ages := congrArg State.ages fields
    refine ⟨code,?_,fits,stream,curve,ages⟩
    have rem := congrArg State.remaining fields
    change t.remaining=st.remaining-25 at rem
    change t.remaining<2^32;omega
  · simp [enough,guard,failure] at ran

theorem framedSignature {left : Option α} {r : α → Unit × State → Prop} {out : α → State → Prop}
    (host : ReleaseMachine.Host) (os : List Nat) (pc : Nat) (h flag : UInt8) (st : State) (family : h.toNat/16=13)
    (related : Option.Rel r left (sigHash true host os.head? pc (h.toNat%16) {st with code:=[flag]}))
    (step : ∀ g v,sigHash true host os.head? pc (h.toNat%16) {st with code:=[flag]}=some v → r g v → v.2.code=[] ∧ out g v.2) :
    Option.Rel out left (ordinary host os pc h [flag] st) := by
  rw [←sourceOrdinary_eq]
  let op := sigHash true host os.head? pc (h.toNat%16)
  have pick : sourceExecute host os pc h=op := by
    have hf : (ReleaseMachine.family h).val=13 := family
    have route : CSource.BaseExec.route (ReleaseMachine.family h).val=.helper .sighash := by
      rw [CSource.BaseExec.route_eq];simp [CSource.BaseExec.wire,hf]
    simp only [sourceExecute_route,hf,if_neg (by decide : ¬13=11)]
    change baseTarget true host os.head? pc (h.toNat%16) (CSource.BaseExec.route 13)=op
    rw [←hf,route];rfl
  change Option.Rel out left (framed (sourceExecute host os pc h) [flag] st)
  rw [pick]
  change Option.Rel out left (do let (_,t) ← op {st with code:=[flag]};guard t.code.isEmpty;pure t)
  change Option.Rel r left (op {st with code:=[flag]}) at related
  generalize ran : op {st with code:=[flag]}=res at related ⊢
  cases related with
  | none => exact .none
  | some q =>
    obtain ⟨empty,rep⟩ := step _ _ ran q
    simp only [Option.bind_some,bind,empty,List.isEmpty_nil,guard,if_true,pure]
    exact .some rep

end RegScript.NanoBase.WalkTransaction
