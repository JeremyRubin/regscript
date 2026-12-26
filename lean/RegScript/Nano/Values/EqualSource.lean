import RegScript.Nano.Operand.Bounds
import RegScript.Nano.Program.FramedPolicy
import RegScript.Nano.Meter.MeterCharge

namespace RegScript.NanoBase.WalkEqual
open OperandFrame ReleaseMachine

abbrev Right := ReleaseEqualFields.Right

def Right.read (r : Right) (ord : Option Nat) (st : State) : Option (Bytes × State) :=
  match r with
  | .selected sel _ => ReleaseMachine.source ord sel {st with code:=[]}
  | .literal _ v _ => some (v,{st with code:=[]})

private theorem expense (x y : Bytes) (st : State) (empty : st.code=[]) :
    FramedPolicy.finish ((do debit (VM.units (max x.length y.length)); guard (x==y) : Op Unit) st)=
      (WalkMeter.chargeState st (VM.units (max x.length y.length)) 0).bind (fun t => if x=y then some t else none) := by
  have gd (p : Prop) [Decidable p] (s : State) :
      (guard p : Op Unit) s=if p then some ((),s) else none := by by_cases h : p <;> simp [guard,h] <;> rfl
  by_cases same : x=y
  · subst y
    by_cases paid : VM.units x.length≤st.remaining <;>
      simp [bind,StateT.bind,FramedPolicy.finish,debit,WalkMeter.chargeState,WalkMeter.paid,gd,paid,empty] <;> rfl
  · by_cases paid : VM.units (max x.length y.length)≤st.remaining <;>
      simp [bind,StateT.bind,FramedPolicy.finish,debit,WalkMeter.chargeState,WalkMeter.paid,gd,same,paid]

private def readOther (ord : Option Nat) : Op Bytes := do
  let sel ← codeByte
  if sel=255 then
    let n ← codeByte
    if n.toNat < 127 then failure else takeCode n.toNat
  else if sel.toNat ≥ 128 then takeCode (sel.toNat - 128)
  else ReleaseMachine.source ord sel

private theorem readOther_eq (r : Right) (st : State) (code : st.code=r.wire) (ord : Option Nat) :
    readOther ord st=r.read ord st := by
  cases r with
  | selected tag scalar =>
    change st.code=[tag] at code
    have ne : tag ≠ 255 := by intro e; subst tag; contradiction
    simp [readOther,Right.read,codeByte,bind,StateT.bind,code,ne,Nat.not_le.mpr scalar]
  | literal n bytes width =>
    simp only [ReleaseEqualFields.Right.wire] at code
    have take : Wire.span n.toNat bytes=some (bytes,[]) := by simpa using Wire.span_append bytes [] n.toNat width
    split at code
    · rename_i short
      have cast : (128 + n.toNat).toUInt8.toNat = 128 + n.toNat :=
        UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
      have ne : (128 + n.toNat).toUInt8 ≠ 255 := by intro eq; rw [eq] at cast; simp at cast; omega
      have size : (128 + n.toNat).toUInt8.toNat - 128 = n.toNat := by omega
      have high : (128 + n.toNat).toUInt8.toNat ≥ 128 := by omega
      simp only [readOther,Right.read,codeByte,code,bind,StateT.bind,takeCode,ne,if_false,high,if_true,size,take,
        pure,Option.bind_some]
    · rename_i long
      simp [readOther,Right.read,codeByte,code,bind,StateT.bind,takeCode,take,long]

/-- Consume the two wire operands and charge once for the longer value.
A scalar right operand can make its own charged bank read. -/
theorem sourceFrame (host : ReleaseMachine.Host) (os : List Nat) (off : Nat) (h : UInt8)
    (r : Right) (st : State) (group : h.toNat/16=12) (fit : StoreFrame.fits bs cs st) :
    ordinary host os off h r.wire st=
      (ReleaseMachine.source os.head? (h.toNat%16).toUInt8 {st with code:=r.wire}).bind (fun a =>
        (r.read os.head? a.2).bind (fun b =>
          (WalkMeter.chargeState b.2 (VM.units (max a.1.length b.1.length)) 0).bind
            (fun t => if a.1=b.1 then some t else none))) := by
  have family : (ReleaseMachine.family h).val=12 := group
  let start := {st with code:=r.wire}
  let dst := (h.toNat%16).toUInt8
  let ord := os.head?
  have opcode : execute host os off h=verifyEqual false ord (h.toNat%16) := by
    simp [execute,family,CSource.BaseExec.wire,baseTarget,ord]
  have definition : verifyEqual false ord (h.toNat%16)=
      (do let a ← ReleaseMachine.source ord dst; let b ← readOther ord; debit (VM.units (max a.length b.length)); guard (a==b) : Op Unit) := by
    simp only [verifyEqual,CSource.ReleaseEffects.choose_eq,effects,CSource.ReleaseEffects.takeCode_eq,Bool.false_eq_true,if_false,readOther,bind_assoc]
    apply congrArg (fun post => ReleaseMachine.source ord dst >>= post)
    funext a
    apply congrArg (fun post => codeByte >>= post)
    funext sel
    by_cases literal : sel=255
    · simp only [literal,if_true,bind_assoc]
      apply congrArg (fun post => codeByte >>= post)
      funext n
      split <;> rfl
    by_cases high : 128 ≤ sel.toNat <;> simp [literal,high]
  rw [ordinary,opcode,definition]
  change FramedPolicy.finish (((ReleaseMachine.source ord dst start).bind (fun a =>
    (readOther ord a.2).bind (fun b => ((do debit (VM.units (max a.1.length b.1.length)); guard (a.1==b.1) : Op Unit) b.2)))))=_
  cases first : ReleaseMachine.source ord dst start with
  | none => rfl
  | some a =>
    obtain ⟨x,s⟩ := a
    have fields := (sourceResult start fit ord dst x s first).2
    have code : s.code=r.wire := congrArg State.code fields
    have valid : StoreFrame.fits bs cs s := by rw [fields];exact fit
    simp only [Option.bind_some,readOther_eq r s code ord]
    cases second : r.read ord s with
    | none => rfl
    | some b =>
      obtain ⟨y,t⟩ := b
      have empty : t.code=[] := by
        cases r with
        | selected tag scalar => exact congrArg State.code (sourceResult {s with code:=[]} valid ord tag y t second).2
        | literal n bytes width => cases second;rfl
      exact expense x y t empty

end RegScript.NanoBase.WalkEqual
