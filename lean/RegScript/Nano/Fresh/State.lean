import RegScript.Nano.Fresh.Array

set_option maxRecDepth 8192

namespace RegScript.NanoBase.FreshBank
open CandidateProbe OperandFrame ReleaseMachine

private def description (cap word step : BitVec 32) : ReleaseDirectory.Bank :=
  ⟨0,cap.toNat,word.toNat,step.toNat,0⟩

def described (p : Ports n) (f : Frame n) (i : Fin 64) :=
  description (capacity p f i) (width p f i) (stride p f i)

def initialBank (p : Ports n) (f : Frame n) (i : Fin 64) := ReleaseInterpreter.freshBank (described p f i)

def banks (p : Ports n) (f : Frame n) :=
  (List.ofFn (initialBank p f)).take (active p f)

private theorem bank_at (p : Ports n) (f : Frame n) (i : Fin 64) :
    (banks p f)[i.val]? =
      if i.val<(active p f) then some (initialBank p f i) else none := by
  by_cases yes : i.val<(active p f)
  · simp only [banks,List.getElem?_take_of_lt yes,List.getElem?_ofFn,i.isLt,dif_pos,yes,if_true]
  · simp [banks,yes,List.getElem?_take_eq_none (Nat.le_of_not_gt yes)]

/-- Read back the initialized banks in declaration order. Offsets and
strides are used for arena placement; execution retains the width,
capacity, initial live values and variable-width flag of each release bank. -/
theorem banks_eq (p : Ports n) (f : Frame n) (ds : List ReleaseDirectory.Bank) (limit : ds.length≤64)
    (len : (PinnedWord.value p.count f).toNat=ds.length)
    (rows : ∀ (i : Fin 64) (b : ReleaseDirectory.Bank), ds[i.val]?=some b →
      (capacity p f i).toNat=b.capacity ∧ (width p f i).toNat=b.widthWord ∧ (stride p f i).toNat=b.stride) :
    banks p f=ReleaseInterpreter.initialBanks ds := by
  by_cases empty : ds=[]
  · subst ds
    have zero : (PinnedWord.value p.count f).toNat=0 := len
    rw [banks,active,zero]
    rw [show max 1 0=1 from rfl,List.ofFn_succ]
    simp only [List.take_succ_cons,List.take_zero,initialBank,described,capacity,width,stride,zero,if_true]
    rfl
  have count : active p f=ds.length := by
    rw [active,len,Nat.max_eq_right (List.length_pos_iff.mpr empty)]
  have initial : ReleaseInterpreter.initialBanks ds=ds.map ReleaseInterpreter.freshBank := by
    cases ds with | nil => contradiction | cons => rfl
  rw [initial]
  apply List.ext_getElem?
  intro k
  by_cases inside : k<ds.length
  · let i : Fin 64 := ⟨k,by omega⟩
    have member : ds[i.val]? = some ds[k] := List.getElem?_eq_getElem inside
    obtain ⟨capEq,widthEq,strideEq⟩ := rows i ds[k] member
    change (banks p f)[i.val]?=_
    rw [bank_at,if_pos (show i.val<(active p f) by rw [count]; exact inside),
      List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some]
    simp only [initialBank,described,description,ReleaseInterpreter.freshBank,ReleaseDirectory.Bank.width,
      ReleaseDirectory.Bank.variable,ReleaseDirectory.Bank.initialValues,ReleaseDirectory.Bank.count,
      ReleaseDirectory.Bank.array,ReleaseDirectory.Bank.zeroValue,capEq,widthEq,strideEq]
    rfl
  · have count : (banks p f).length=ds.length := by simp [banks,count,Nat.min_eq_left limit]
    simp [List.getElem?_eq_none (by omega : (banks p f).length≤k),
      List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside : (ds.map ReleaseInterpreter.freshBank).length≤k)]

private theorem slice_bits (f : Frame m) (l : Layout w m) (p : Fin k → Fin m) (offset : Nat)
    (hk : offset+k≤w) (same : ∀ i, p i = l.pin ⟨offset+i.val,by have := i.isLt; omega⟩) :
    number f p = ((bits (l.get f)).extractLsb' offset k).toNat := by
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<k)=true from decide_eq_true hi,Bool.true_and,
    bits_at _ (⟨offset+i,by omega⟩ : Fin w),bits_at _ (⟨i,hi⟩ : Fin k)]
  exact congrArg f (same ⟨i,hi⟩)

private theorem declared (p : Ports n) (f : Frame n) (id : Fin 64) (b : Bank)
    (ok : (banks p f)[id.val]?=some b) :
    id.val<(active p f) ∧ initialBank p f id=b := by
  rw [bank_at] at ok
  split at ok
  · exact ⟨by assumption,Option.some.inj ok⟩
  · contradiction

private theorem config_fields (cap word step : BitVec 32) :
    let z := config cap word step
    let d := description cap word step
    z.getLsbD 0 = true ∧ z.getLsbD 1 = d.variable ∧
      (z.extractLsb' 2 10).toNat=d.width ∧ (z.extractLsb' 12 64).toNat=d.count ∧
      (z.extractLsb' 76 64).toNat=d.capacity := by
  have fields : let z := config cap word step
      z.getLsbD 0=true ∧ z.getLsbD 1=((0#22 ++ word.extractLsb' 0 10) != step) ∧
      z.extractLsb' 2 10=word.extractLsb' 0 10 ∧
      z.extractLsb' 12 64=(if word.getLsbD 10 then cap.setWidth 64 else 0) ∧
      z.extractLsb' 76 64=cap.setWidth 64 := by
    simp (disch := decide) only [config, BitVec.getLsbD_append, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_left]
    cases word.getLsbD 10 <;> simp [BitVec.setWidth_eq_append]
  obtain ⟨present,var,w,n,c⟩ := fields
  refine ⟨present,?_,?_,?_,?_⟩
  · rw [var]
    have narrow : (0#22 ++ word.extractLsb' 0 10).toNat = word.toNat%1024 := by
      have extend : (0#22 ++ word.extractLsb' 0 10)=(word.extractLsb' 0 10).setWidth 32 :=
        (BitVec.setWidth_eq_append (by decide : 10 ≤ 32)).symm
      rw [extend,BitVec.toNat_setWidth_of_le (by decide : 10≤32)]
      simp [BitVec.extractLsb'_toNat]
    change ((_ != step) : Bool) = (word.toNat%1024 != step.toNat)
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne]
    rw [←narrow]
    exact not_congr BitVec.toNat_inj.symm
  · rw [w];simp [description,ReleaseDirectory.Bank.width,BitVec.extractLsb'_toNat]
  · rw [n]
    have fit : cap.toNat<2^64 := Nat.lt_trans cap.isLt (by decide)
    change _=if word.getLsbD 10 then cap.toNat else 0
    cases word.getLsbD 10 <;> simp [Nat.mod_eq_of_lt fit]
  · rw [c];simp [description,Nat.mod_eq_of_lt (Nat.lt_trans cap.isLt (by decide : 2^32<2^64))]

private theorem headerField (h : Frame 140) (offset w : Nat) (fit : offset+w≤140) :
    bits (fun i : Fin w => h ⟨offset+i.val,by have := i.isLt;omega⟩)=(bits h).extractLsb' offset w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<w)=true from decide_eq_true hi,Bool.true_and,
    bits_at _ (⟨offset+i,by omega⟩ : Fin 140),bits_at _ (⟨i,hi⟩ : Fin w)]

/-- Recover the release bank from its installed header and the initialized live prefix. -/
theorem represents (p : Ports n) (source : Frame n) (cs : Nat) (f : Frame (StoreFrame.size 64 cs))
    (stream : Bytes) (remaining : Nat)
    (configWords : ∀ i, bits ((StoreFrame.bankConfig i cs).get f)=expected p i source)
    (registers : ∀ i, ((StoreFrame.store 64 cs).register i).get f=BankProgram.encodeValue 520 [])
    (rows : ∀ id j, ∃ old : Frame Width, old live=false ∧
      (((StoreFrame.store 64 cs).bank id).slots j).get f=initializedRow ((StoreFrame.bankConfig id cs).get f) j old)
    (room : ∀ i, i.val<(active p source) →
      0<(capacity p source i).toNat ∧ (capacity p source i).toNat≤cs ∧ (described p source i).width≤520) :
    StoreHolds (StoreFrame.store 64 cs) f {banks:=banks p source,stream,remaining} := by
  let bank := fun i => (StoreFrame.store 64 cs).bank i
  let cfg := fun i : Fin 64 => StoreFrame.bankConfig i cs
  have presence (i : Fin 64) : f (bank i).present = (bits ((cfg i).get f)).getLsbD 0 :=
    (bits_at ((cfg i).get f) ⟨0,by decide⟩).symm
  have var (i : Fin 64) : f (bank i).variableWidth = (bits ((cfg i).get f)).getLsbD 1 :=
    (bits_at ((cfg i).get f) ⟨1,by decide⟩).symm
  have wc (i : Fin 64) := slice_bits (k:=10) f (cfg i) (bank i).width 2 (by decide) (by
    intro j; apply Fin.ext
    let start := (16+i.val*(1+cs)+0)*Width
    change start+2+j.val=start+0+(2+j.val)
    omega)
  have nc (i : Fin 64) := slice_bits (k:=64) f (cfg i) (bank i).count.pin 12 (by decide) (by
    intro j; apply Fin.ext
    let start := (16+i.val*(1+cs)+0)*Width
    change start+12+j.val=start+0+(12+j.val)
    omega)
  have cc (i : Fin 64) := slice_bits (k:=64) f (cfg i) (bank i).capacity 76 (by decide) (by
    intro j; apply Fin.ext
    let start := (16+i.val*(1+cs)+0)*Width
    change start+76+j.val=start+0+(76+j.val)
    omega)
  have header (i : Fin 64) (inside : i.val<(active p source)) :
      bits ((cfg i).get f)=config (capacity p source i) (width p source i) (stride p source i) := by
    rw [configWords,expected,if_pos inside]
  refine {
    reg := fun i => ?_, installed := fun i => ?_, count := fun i b h => ?_,
    capacity := fun i b h => ?_, width := fun i b h => ?_, variableWidth := fun i b h => ?_,
    room := fun i b h => ?_, occupied := fun i b h j => ?_, value := fun i b h j inside => ?_ }
  · change BankProgram.decodeRow 520 _ = []
    rw [registers,BankProgram.decode_encode _ _ (by decide) (by decide)]
  · rw [presence,configWords,expected,bank_at]
    split
    · exact (config_fields ..).1
    · rfl
  all_goals obtain ⟨installed,rfl⟩ := declared p source i b h
  · rw [nc,header i installed,(config_fields ..).2.2.2.1]
    simp [initialBank,ReleaseInterpreter.freshBank,ReleaseDirectory.Bank.initialValues,described]
  · rw [cc,header i installed,(config_fields ..).2.2.2.2]; rfl
  · rw [wc,header i installed,(config_fields ..).2.2.1]; rfl
  · rw [var,header i installed,(config_fields ..).2.1]; rfl
  · refine ⟨?_,room i installed⟩
    simp [initialBank,ReleaseInterpreter.freshBank,ReleaseDirectory.Bank.initialValues,ReleaseDirectory.Bank.count]
    split <;> omega
  all_goals
    let d := described p source i
    let cfgRow := (cfg i).get f
    obtain ⟨old,empty,slot⟩ := rows i j
    have cnt : headerCount cfgRow=d.count :=
      (congrArg BitVec.toNat (headerField cfgRow 12 64 (by decide))).trans
        (by rw [show bits cfgRow=_ from header i installed];exact (config_fields ..).2.2.2.1)
    have wides : headerWidth cfgRow=d.width :=
      (congrArg BitVec.toNat (headerField cfgRow 2 10 (by decide))).trans
        (by rw [show bits cfgRow=_ from header i installed];exact (config_fields ..).2.2.1)
    have isVar : cfgRow ⟨1,by decide⟩=d.variable := (bits_at cfgRow ⟨1,by decide⟩).symm.trans
      (by rw [show bits cfgRow=_ from header i installed];exact (config_fields ..).2.1)
    have zero : headerZero cfgRow=d.zeroValue := by rw [headerZero,wides,isVar,ReleaseDirectory.Bank.zeroValue]
    have small : d.zeroValue.length≤520 := by
      have widthOK := (room i installed).2.2
      change d.width≤520 at widthOK
      simp only [ReleaseDirectory.Bank.zeroValue];split <;> simp_all
    change _=initializedRow cfgRow j old at slot
    rw [initializedRow,cnt,zero] at slot
  · change f _=decide (j.val<(List.replicate d.count d.zeroValue).length)
    rw [List.length_replicate]
    by_cases used : j.val<d.count
    · rw [if_pos used] at slot
      exact (congrFun slot live).trans (by simp [BankProgram.encodeValue,OperandFrame.live,small,used])
    · rw [if_neg used] at slot
      exact (congrFun slot live).trans (by simp [empty,used])
  · change j.val<(List.replicate d.count d.zeroValue).length at inside
    rw [List.length_replicate] at inside
    rw [if_pos inside] at slot
    change BankProgram.decodeRow 520 _=(List.replicate d.count d.zeroValue).reverse[j.val]'(by simpa using inside)
    exact (congrArg (BankProgram.decodeRow 520) slot).trans
      ((BankProgram.decode_encode 520 d.zeroValue small small).trans (by simp only [List.reverse_replicate,List.getElem_replicate]))

end RegScript.NanoBase.FreshBank
