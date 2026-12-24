import RegScript.Nano.Meter.MeteredOperand
import RegScript.Nano.Values.EncodingSource

namespace RegScript.NanoBase.WalkEncoding
open ReleaseMachine OperandFrame

private theorem badPack (fmt : UInt8) (big : 2<fmt.toNat) (x : UInt64) : ReleaseWords.pack fmt x=none := by
  unfold ReleaseWords.pack
  split <;> simp_all

private theorem badUnpack (fmt : UInt8) (big : 2<fmt.toNat) (x : Bytes) : ReleaseWords.unpack fmt x=none := by
  unfold ReleaseWords.unpack
  split <;> simp_all

/-- An unknown format rejects even when the input selector is a metered
bank read or its value is wider than the integer boundary. -/
theorem invalidSource (pack : Bool) (host : Host) (os : List Nat) (off : Nat) (h sel fmt : UInt8) (st : State)
    (group : h.toNat/16=11) (big : 2<fmt.toNat) (fit : StoreFrame.fits bs cs st) :
    ordinary host os off h [if pack then 46 else 45,sel,fmt] st=none := by
  let kind : UInt8 := if pack then 46 else 45
  let e := effects os.head?
  have route : runArm false host os kind (h.toNat%16) (CSource.ReleaseRoute.wireArm kind)=
      ReleaseWords.boundary e kind (h.toNat%16) := by cases pack <;> rfl
  have select (s : State) (t : State) (x : Bytes)
      (got : ReleaseMachine.source os.head? sel {s with code:=[fmt]}=some (x,t)) (good : StoreFrame.fits bs cs s) :
      t.code=[fmt] := congrArg State.code (sourceResult {s with code:=[fmt]} good os.head? sel x t got).2
  have liftNone {α : Type} (s : State) : (liftM (none : Option α) : ReleaseMachine.Op α) s=none := rfl
  rw [FramedPolicy.ordinary host os off h kind [sel,fmt] st group (by cases pack <;> rfl) (by cases pack <;> rfl),route]
  cases pack <;>
    simp only [kind,if_true,Bool.false_eq_true,if_false,ReleaseWords.boundary,ReleaseWords.operand,e,effects,
      bind,StateT.bind,codeByte,pure,Option.bind_some]
  all_goals cases got : ReleaseMachine.source os.head? sel {st with code:=[fmt]} with
  | none => rfl
  | some a =>
    obtain ⟨x,t⟩ := a
    have tape := select st t x got fit
    simp only [Option.bind_some,tape,Option.bind_none,badUnpack fmt big,badPack fmt big,liftNone]
    first | rfl | by_cases width : x.length=8 <;> simp [guard,width,bind,pure,failure,FramedPolicy.finish]
open CandidateProbe OperandFrame ControlBranch

/-- A format outside the three-entry dispatch table rejects for any
length, including a missing or out-of-range source operand. -/
theorem invalidPlan (st : Layout (StoreFrame.size bs cs) m) (l r : Layout Width m) (apart : before l r)
    (short : 8≤bs) (charge : Nat → Body m) (code : UlebSelect.BytePins m) (dst pc : Nat) (pack : Bool)
    (sel fmt : UInt8) (bad : 2<fmt.toNat) (f : Frame m) (operand : octet f (code (pc+2))=sel)
    (tape : ∀ g,eval (WalkValue.source st l short charge sel.toNat (.action .skip)) f=some g →
      octet g (code (pc+3))=fmt) :
    eval (plan st l r apart short charge code dst (if pack then 46 else 45) pc 4) f=none := by
  have parsed (k : Nat → Plan m) := TapeInvocation.selectWord (code (pc+2)) 255 sel.toNat k f (congrArg UInt8.toNat operand)
    (by have := sel.toNat_lt;omega)
  have reject (g : Frame m) (k : Nat → Plan m) (bytes : octet g (code (pc+3))=fmt) :
      eval (.word (code (pc+3)) 2 k) g=none := by
    change (if (octet g (code (pc+3))).toNat≤2 then _ else _)=_
    rw [bytes,if_neg (by omega)]
  cases pack <;> simp only [plan,Bool.false_eq_true,if_false,if_true,Nat.reduceEqDiff,parsed] <;> rw [WalkValue.source_bind]
  all_goals cases hit : eval (WalkValue.source st l short charge sel.toNat (.action .skip)) f with
  | none => rfl
  | some g =>
    simp only [Option.bind_some]
    change (if number g (rowSize l.pin)≤9 then _ else _)=_
    split
    · exact reject g _ (tape g hit)
    · rfl

end RegScript.NanoBase.WalkEncoding
