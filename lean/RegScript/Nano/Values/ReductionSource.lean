import RegScript.Nano.Values.DigitsSource

namespace RegScript.NanoBase.WalkReduction
open OperandFrame ReleaseMachine

def second (ord : Option Nat) (rhs flags : UInt8) : Op Bytes :=
  if flags.toNat < 128 then pure [] else ReleaseMachine.source ord rhs

private theorem publish (dst : Nat) (out : Option Bytes) (t : State) (empty : t.code=[]) :
    FramedPolicy.finish (((do let v ← liftM out; ReleaseMachine.write dst v) : Op Unit) t) =
    out.bind (fun v => (ReleaseMachine.write dst v t).map Prod.snd) := by
  cases out with
  | none => rfl
  | some v =>
    change FramedPolicy.finish (ReleaseMachine.write dst v t) = _
    simp only [FramedPolicy.finish,bind,guard,pure,Option.bind_some]
    have eq := WalkPayload.frameResult dst v t
    rw [empty,List.isEmpty_nil,if_pos rfl] at eq
    exact eq.trans (bind_pure_comp (m:=Option) Prod.snd _)

theorem reductionSource (host : Host) (os : List Nat) (pc : Nat) (h x y flags : UInt8) (st : State)
    (family : h.toNat/16=10) (fits : StoreFrame.fits bs cs st) :
    ordinary host os pc h [x,y,flags] st =
      (ReleaseMachine.source os.head? x {st with code:=[]}).bind (fun a =>
        (second os.head? y flags a.2).bind (fun b =>
          (ReleaseReduction.output y flags a.1 b.1).bind (fun v =>
            (ReleaseMachine.write (h.toNat%16) v b.2).map Prod.snd))) := by
  have fam : (ReleaseMachine.family h).val=10 := family
  have op : execute host os pc h=ReleaseMachine.reduceBytes false os.head? (h.toNat%16) := by
    simp [execute,fam,CSource.BaseExec.wire,baseTarget]
  rw [ordinary,op]
  let start := {st with code:=[]}
  simp only [ReleaseMachine.reduceBytes,CSource.ReleaseEffects.choose_eq,effects,bind]
  change FramedPolicy.finish ((ReleaseMachine.source os.head? x start).bind _)=_
  cases got : ReleaseMachine.source os.head? x start with
  | none => rfl
  | some a =>
    obtain ⟨av,t⟩ := a
    have result := sourceResult start fits os.head? x av t got
    have code : t.code=[] := congrArg State.code result.2
    have tfit : StoreFrame.fits bs cs t := by rw [result.2];exact fits
    simp only [Option.bind_some]
    change FramedPolicy.finish ((second os.head? y flags t).bind _)=_
    cases got2 : second os.head? y flags t with
    | none => rfl
    | some b =>
      obtain ⟨bv,u⟩ := b
      have endcode : u.code=[] := by
        unfold second at got2
        split at got2
        · change some ([],t) = some (bv,u) at got2
          cases got2;exact code
        · exact (congrArg State.code (sourceResult t tfit os.head? y bv u got2).2).trans code
      exact publish _ _ _ endcode

end RegScript.NanoBase.WalkReduction
