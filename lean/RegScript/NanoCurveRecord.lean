import RegScript.Nano.Walk.Curve

namespace RegScript.NanoBase.WalkCurve
open OperandFrame CandidateProbe

/-- Only mode and the declared field bytes are persistent. Signature
operands and unused explicit-parameter lanes may be overwritten. -/
def Stored (t : Layout width m) (f : Frame m) : VM.Domain → Prop
  | .named id => (mode t).get f=fun j => id.val.testBit j.val
  | .explicit w fields => ∃ fit : w≤66, 0<w ∧ (mode t).get f=(fun j => (w+1).testBit j.val) ∧
      fields=List.ofFn fun i : Fin (6*w) => octet f (fun j => (parameters t).pin ⟨8*i.val+j.val,by have := i.isLt;have := j.isLt;omega⟩)

theorem observed (t : Layout width m) (w : Nat) (fit : w≤66) (f : Frame m) :
    (fieldPins t w fit).map (octet f)=List.ofFn (fun i : Fin (6*w) => octet f (fun j => (parameters t).pin ⟨8*i.val+j.val,by have := i.isLt;have := j.isLt;omega⟩)) := by
  rw [fieldPins,List.map_ofFn];rfl

theorem mode_before_parameters (t : Layout width m) : before (mode t) (parameters t) :=
  embedding_before t _ _ (by intro i; have := i.isLt; simp [Layout.slice];omega)

theorem arg_before_mode (t : Layout width m) (arg : Fin 3) : before (argument t arg) (mode t) :=
  embedding_before t _ _ (by intro i; have := i.isLt;have := arg.isLt;simp [Layout.slice];omega)

theorem arg_before_parameters (t : Layout width m) (arg : Fin 3) : before (argument t arg) (parameters t) :=
  embedding_before t _ _ (by intro i;have := i.isLt;have := arg.isLt;simp [Layout.slice];omega)

theorem distinct_args (t : Layout width m) (a b : Fin 3) (distinct : a≠b) :
    before (argument t a) (argument t b) := by
  have ne : a.val≠b.val := fun eq => distinct (Fin.ext eq)
  apply embedding_before
  intro i
  have := i.isLt
  change i.val<4171 at this
  simp [Layout.slice]
  simp only [Width, show BankProgram.bits 520=4171 from rfl] at *;omega

theorem sameStored (t : Layout width m) (f g : Frame m) (d : VM.Domain) (stored : Stored t f d)
    (kind : (mode t).get g=(mode t).get f) (bytes : (parameters t).get g=(parameters t).get f) : Stored t g d := by
  cases d with
  | named id => exact kind.trans stored
  | explicit w xs =>
    obtain ⟨fit,pos,tag,fields⟩ := stored
    refine ⟨fit,pos,kind.trans tag,fields.trans ?_⟩
    apply congrArg List.ofFn;funext i
    apply UInt8.toBitVec_inj.mp;apply congrArg bits;funext j
    exact (congrFun bytes ⟨8*i.val+j.val,by have := i.isLt;have := j.isLt;omega⟩).symm

theorem insideStored (outer : Layout n m) (t : Layout width n) (f : Frame m) (d : VM.Domain) :
    Stored (outer.inside t) f d ↔ Stored t (outer.get f) d := by cases d <;>rfl

theorem putNamed (t : Layout width m) (id : Fin 2) (f : Frame m) :
    Stored t ((mode t).put f fun k => id.val.testBit k.val) (.named id) := Layout.get_put .. 

end RegScript.NanoBase.WalkCurve
