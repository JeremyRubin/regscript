import RegScript.Nano.Values.DigitsSource
import RegScript.Nano.Values.FieldDigits

namespace RegScript.NanoBase.WalkFields
open ReleaseMachine OperandFrame VM

def iteration (flags : UInt8) (ord : Option Nat) := if 64≤flags.toNat%128 then ord else some 0

theorem sliceFlags (flags : UInt8) : (flags &&& 63).toNat=flags.toNat%64 ∧
    (flags &&& 64 != 0)=(decide (64≤flags.toNat%128)) ∧ decide (flags≥128)=decide (128≤flags.toNat) := by
  have all : ∀ i : Fin 256,let b := i.val.toUInt8
      (b &&& 63).toNat=b.toNat%64 ∧ (b &&& 64 != 0)=(decide (64≤b.toNat%128)) ∧ decide (b≥128)=decide (128≤b.toNat) := by decide +kernel
  exact (show flags.toNat.toUInt8=flags from UInt8.ofNat_toNat) ▸ all ⟨flags.toNat,flags.toNat_lt⟩

def slicedResult (flags : UInt8) (start width out : Nat) (ord : Nat) (x : Bytes) : Option Bytes :=
  let unit := if 128≤flags.toNat then 8 else 1
  let offset := (start+ord*width)*unit;let bits := width*unit
  if 0<out ∧ bits≤8*out ∧ offset+bits≤8*x.length then some (bigEndian (field (unsigned x) (8*x.length) offset bits) out)
  else none

set_option linter.unusedSimpArgs false in
theorem sliceSource (host : Host) (os : List Nat) (pc : Nat) (h flags start width out : UInt8) (st : State)
    (header : h.toNat/16=3) (fit : StoreFrame.fits bs cs st) :
    ordinary host os pc h [flags,start,width,out] st=
      (ReleaseMachine.source os.head? (flags &&& 63) {st with code:=[start,width,out]}).bind fun a =>
        (iteration flags os.head?).bind fun ord => (slicedResult flags start.toNat width.toNat out.toNat ord a.1).bind fun bs =>
        (WalkMeter.chargeState {a.2 with code:=[]} (units out.toNat) 0).bind fun paid =>
          (ReleaseMachine.write (h.toNat%16) bs paid).map Prod.snd := by
  have fam : (ReleaseMachine.family h).val=3 := header
  have op : execute host os pc h=ReleaseMachine.slice false os.head? (h.toNat%16) := by simp [execute,fam,CSource.BaseExec.wire,baseTarget]
  rw [ordinary,op]
  let src := {st with code:=[start,width,out]}
  have lift_ {α} (v : Option α) (s : State) : (liftM v : Op α) s=v.map (fun a => (a,s)) := by cases v <;>rfl
  simp only [ReleaseMachine.slice,Bool.false_eq_true,if_false,CSource.ReleaseEffects.choose_eq,effects,bind,StateT.bind]
  change FramedPolicy.finish ((ReleaseMachine.source os.head? (flags &&& 63) src).bind _)=_
  cases got : ReleaseMachine.source os.head? (flags &&& 63) src with
  | none => rfl
  | some x =>
    obtain ⟨v,t⟩ := x
    have code : t.code=[start,width,out] := congrArg State.code (sourceResult src fit _ _ _ _ got).2
    have flags_ := sliceFlags flags
    let t' := {t with code:=[]}
    have out_ (n) : sliceOut false v (flags≥128) (start.toNat+n*width.toNat) width.toNat out.toNat=slicedResult flags start.toNat width.toNat out.toNat n v := by
      simp only [sliceOut,slicedResult,flags_.2.2,decide_eq_true_eq,guard,bind,pure,Bool.false_eq_true,if_false]
      split <;> split <;> simp_all
    have finish_ (n) :
        FramedPolicy.finish (((liftM (sliceOut false v (flags≥128) (start.toNat+n*width.toNat) width.toNat out.toNat) : Op Bytes) t').bind (fun p => ((do debit (units out.toNat); ReleaseMachine.write (h.toNat%16) p.1) : Op Unit) p.2)) =
        (slicedResult flags start.toNat width.toNat out.toNat n v).bind (fun bs => (WalkMeter.chargeState t' (units out.toNat) 0).bind (fun paid => (ReleaseMachine.write (h.toNat%16) bs paid).map Prod.snd)) := by
      rw [lift_,out_]
      cases slicedResult flags start.toNat width.toNat out.toNat n v with
      | none => rfl
      | some bs => exact paidWrite _ _ _ t
    simp only [Option.bind_some,StateT.bind,bind,codeByte,code,pure,flags_.2.1,decide_eq_true_eq]
    by_cases indexed : 64≤flags.toNat%128
    · rw [if_pos indexed]
      cases ord : os.head? with
      | none => simp only [iteration,if_pos indexed,ord];rfl
      | some n => simpa only [iteration,if_pos indexed,ord,Option.bind_some,StateT.bind,StateT.pure,bind,pure,lift_,Option.map_some,t'] using finish_ n
    · simpa only [iteration,if_neg indexed,Option.bind_some,StateT.bind,StateT.pure,bind,pure,lift_,Option.map_some,t'] using finish_ 0

end RegScript.NanoBase.WalkFields
