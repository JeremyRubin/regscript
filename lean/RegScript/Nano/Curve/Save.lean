import RegScript.Nano.Curve.Record

namespace RegScript.NanoBase.WalkCurve
open OperandFrame CandidateProbe

def fieldRegion (t : Layout width m) (w : Nat) (fit : w≤66) := (parameters t).inside
  (Layout.slice 0 (by omega) : Layout (6*w*8) (6*66*8))

def saveFrame (t : Layout width m) (code : UlebSelect.BytePins m) (pc w : Nat) (fit : w≤66) (f : Frame m) :=
  (fieldRegion t w fit).put f (fun i => f (code (pc+i.val/8) ⟨i.val%8,by omega⟩))

private theorem identity (j : Fin m) : (Layout.slice 0 (by omega) : Layout m m).pin j=j := by apply Fin.ext;simp [Layout.slice]

theorem save_eq (t : Layout width m) (code : UlebSelect.BytePins m) (pc w : Nat) (fit : w≤66) (f : Frame m)
    (off : ∀ j k, t.localPin (code (pc+j) k)=none) : run (save t code pc w fit) f=some (saveFrame t code pc w fit f) := by
  let whole := (Layout.slice 0 (by omega) : Layout m m)
  let region := fieldRegion t w fit
  let pins := fun (i : Fin (6*w*8)) => (Source.pin (code (pc+i.val/8) ⟨i.val%8,by omega⟩) : Source m)
  change run (whole.load region pins (List.finRange _)) f=_
  have routed (i j) (h : pins i=.pin j) : region.localPin (whole.pin j)=none := by
    have same := Source.pin.inj h
    rw [←same,identity]
    simp [region,fieldRegion,parameters,Layout.inside,off]
  rw [Layout.load_sources whole region pins routed]
  apply congrArg some;apply congrArg (region.put f)
  funext i;exact congrArg f (identity _)

theorem saved_fields (t : Layout width m) (code : UlebSelect.BytePins m) (pc w : Nat) (fit : w≤66) (f : Frame m) :
    (fieldPins t w fit).map (octet (saveFrame t code pc w fit f))=
      (List.range (6*w)).map (fun j => octet f (code (pc+j))) := by
  apply List.ext_getElem (by simp [fieldPins])
  intro i one _
  simp only [List.getElem_map,List.getElem_range,fieldPins,List.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp;apply congrArg bits;funext k
  have bound : i<6*w := by simpa [fieldPins] using one
  let j : Fin (6*w*8) := ⟨8*i+k.val,by have := k.isLt;omega⟩
  have wire : (fieldRegion t w fit).pin j=(parameters t).pin ⟨8*i+k.val,by have := k.isLt;omega⟩ := by
    apply congrArg (parameters t).pin;apply Fin.ext;simp [j,Layout.slice]
  refine (congrArg (saveFrame t code pc w fit f) wire.symm).trans ?_
  change (fieldRegion t w fit).get (saveFrame t code pc w fit f) j=_
  rw [saveFrame,Layout.get_put]
  congr 2
  · dsimp [j];have := k.isLt;omega
  · apply Fin.ext;dsimp [j];have := k.isLt;omega

theorem putExplicit (t : Layout width m) (code : UlebSelect.BytePins m) (pc w : Nat) (fit : w≤66) (pos : 0<w) (f : Frame m) :
    let g := saveFrame t code pc w fit f
    let fields := (List.range (6*w)).map fun i => octet f (code (pc+i))
    Stored t ((mode t).put g fun k => (1+w).testBit k.val) (.explicit w fields) := by
  intro g fields
  refine ⟨fit,pos,?_,?_⟩
  · rw [Layout.get_put,Nat.add_comm 1 w]
  · dsimp only [fields]
    rw [←observed t w fit,←saved_fields t code pc w fit f]
    apply List.map_congr_left
    intro p member
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp member
    subst p
    apply UInt8.toBitVec_inj.mp;apply congrArg bits;funext bit
    have off := before_symm _ _ (mode_before_parameters t) (⟨8*i.val+bit.val,by have := i.isLt;have := bit.isLt;omega⟩ : Fin (6*66*8))
    change _=((mode t).put g _) ((parameters t).pin _)
    simp only [Layout.put,off];rfl

theorem saved_outside (t : Layout width m) (code : UlebSelect.BytePins m) (pc w : Nat) (fit : w≤66)
    (f : Frame m) (j : Fin m) (off : t.localPin j=none) :
    ((mode t).put (saveFrame t code pc w fit f) (fun i => (1+w).testBit i.val)) j=f j := by
  simp [saveFrame,fieldRegion,parameters,mode,Layout.put,Layout.inside,off]

end RegScript.NanoBase.WalkCurve
