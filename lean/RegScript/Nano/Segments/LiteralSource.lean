import RegScript.Nano.Segments.ReadSource
import RegScript.Nano.Payload.Compact
import RegScript.FrameGeometry
import RegScript.Nano.Meter.MeterCharge

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace RegScript.NanoBase.WalkPayload
open ReleaseMachine CandidateProbe

theorem compactBounds (bs tail : Bytes) (n : Nat) (parsed : VM.readCompact bs=some (n,tail)) :
    n<2^64 ∧ tail.length<bs.length ∧ bs.drop (bs.length-tail.length)=tail := by
  have bound : n<2^64 := by
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [Wire.CPolicyFrame.compact_eq] at parsed
      simp only [Wire.CPolicyFrame.parseCompact,bind,Option.bind_eq_some_iff] at parsed
      obtain ⟨_,_,_,_,finished⟩ := parsed
      cases Option.some.inj finished
      exact UInt64.toNat_lt _
  obtain ⟨pre,width,rfl⟩ := Wire.compact_prefix _ _ _ parsed
  have positive : 0<pre.length := by rw [width,Wire.compactWidth];split <;> first | decide | split <;> first | decide | split <;> decide
  exact ⟨bound,by simp;omega,by simp⟩

def literal (inline : Bool) (dst : Nat) (input : Bytes) (st : State) : Option State := do
  let (n,rest) ← VM.readCompact input
  guard (n≤520 ∧ (if inline then n=rest.length else n≤rest.length))
  let paid ← WalkMeter.chargeState {st with code:=[]} (VM.units n) 0
  let advanced := if inline then paid else {paid with stream:=rest.drop n}
  return (← ReleaseMachine.write dst (rest.take n) advanced).2

/-- Writes preserve the instruction suffix used by frame closure. -/
theorem frameResult (dst : Nat) (v : Bytes) (st : State) :
    ((ReleaseMachine.write dst v st).bind fun x => (if x.2.code.isEmpty=true then some () else none).bind fun _ => some x.2)=
      if st.code.isEmpty then (ReleaseMachine.write dst v st).bind (fun pair => some pair.2) else none := by
  cases wrote : ReleaseMachine.write dst v st with
  | none => simp
  | some pair =>
    obtain ⟨⟨⟩,t⟩ := pair
    have fields := congrArg State.code (MountedTrace.writeFields _ _ _ _ wrote)
    have held : t.code=st.code := fields
    simp only [Option.bind_some,held]
    split <;> rfl

set_option linter.unusedSimpArgs false in
theorem literalSource (inline : Bool) (host : Host) (os : List Nat) (off : Nat) (h : UInt8) (args : Bytes) (st : State)
    (family_ : h.toNat/16=11) (arg : inline=false → args=[]) :
    ordinary host os off h ((if inline then 0 else 1)::args) st=
      literal inline (h.toNat%16) (if inline then args else st.stream) st := by
  let dst := h.toNat%16
  have route : execute host os off h=policy host os off dst := by
    unfold execute
    change (if h.toNat / 16 = 11 then _ else _) = _
    rw [if_pos family_]
  unfold ordinary
  rw [route]
  have min_ (a b : Nat) : min a b=a ↔ a≤b := by omega
  cases inline with
  | true =>
    change framed (policy host os off dst) (0::args) st=literal true dst args st
    simp only [framed,policy,bind,StateT.run,StateT.bind,codeByte,pure,Option.bind_some]
    change (do let (_,next) ← (runArm false host os 0 dst .literal).run {st with code:=args}
               guard next.code.isEmpty
               pure next)=_
    unfold runArm
    simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq,if_true,
      CSource.ReleaseEffects.compactCode_eq,CSource.ReleaseEffects.takeCode_eq,
      CSource.ReleaseEffects.choose_eq,effects,bind,StateT.bind,StateT.run,compactCode,literal,pure]
    cases parsed : VM.readCompact args with
    | none => rfl
    | some pair =>
      obtain ⟨n,r⟩ := pair
      have n64 := UInt64.toNat_ofNat_of_lt' (compactBounds args r n parsed).1
      change n.toUInt64.toNat=n at n64
      by_cases size : n≤520 <;> by_cases balance : VM.units n≤st.remaining <;> by_cases fit : n≤r.length
      all_goals simp only [n64,size,balance,guard,WalkMeter.chargeState,WalkMeter.paid,debit,takeCode,
        Wire.span,List.length_take,min_,fit,↓reduceIte,pure,failure,StateT.pure,StateT.failure,bind,
        Option.bind_some,Option.bind_none,true_and,false_and,Nat.add_zero,Bool.false_eq_true,List.isEmpty_nil,if_false,frameResult]

      all_goals by_cases end_ : n=r.length
      all_goals simp [end_,fit] <;> first | rfl | omega
  | false =>
    have noCode := arg rfl
    subst args
    change framed (policy host os off dst) [1] st=literal false dst st.stream st
    simp only [framed,policy,bind,StateT.run,StateT.bind,codeByte,pure,Option.bind_some]
    change (do let (_,next) ← (runArm false host os 1 dst .literal).run {st with code:=[]}
               guard next.code.isEmpty
               pure next)=_
    unfold runArm
    simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq,show (1 : UInt8)≠0 by decide,if_false,
      CSource.ReleaseEffects.choose_eq,effects,bind,StateT.bind,StateT.run,compactStream,literal,pure]
    cases parsed : VM.readCompact st.stream with
    | none => rfl
    | some pair =>
      obtain ⟨n,r⟩ := pair
      have n64 := UInt64.toNat_ofNat_of_lt' (compactBounds st.stream r n parsed).1
      change n.toUInt64.toNat=n at n64
      by_cases size : n≤520 <;> by_cases balance : VM.units n≤st.remaining <;> by_cases fit : n≤r.length
      all_goals simp only [n64,size,balance,guard,WalkMeter.chargeState,WalkMeter.paid,debit,takeStream,
        Wire.span,List.length_take,min_,fit,↓reduceIte,pure,failure,StateT.pure,StateT.failure,bind,
        Option.bind_some,Option.bind_none,true_and,false_and,Nat.add_zero,Bool.false_eq_true,List.isEmpty_nil,if_false,frameResult]

end RegScript.NanoBase.WalkPayload
