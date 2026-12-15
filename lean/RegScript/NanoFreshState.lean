import RegScript.NanoFreshStore

set_option maxRecDepth 8192

namespace RegScript.NanoBase.FreshBank
open CandidateProbe OperandFrame ReleaseMachine

private def width (p : Ports n) (f : Frame n) (i : Fin 64) := PinnedWord.value (p.width i) f
private def capacity (p : Ports n) (f : Frame n) (i : Fin 64) := PinnedWord.value (p.capacity i) f
private def stride (p : Ports n) (f : Frame n) (i : Fin 64) := PinnedWord.value (p.stride i) f

def emptyBank (p : Ports n) (f : Frame n) (i : Fin 64) : Bank :=
  ⟨⟨(width p f i).toNat,(capacity p f i).toNat,width p f i != stride p f i⟩,[]⟩

def banks (p : Ports n) (f : Frame n) :=
  (List.ofFn (emptyBank p f)).take (PinnedWord.value p.count f).toNat

private theorem bank_at (p : Ports n) (f : Frame n) (i : Fin 64) :
    (banks p f)[i.val]? =
      if i.val<(PinnedWord.value p.count f).toNat then some (emptyBank p f i) else none := by
  by_cases yes : i.val<(PinnedWord.value p.count f).toNat
  · simp only [banks,List.getElem?_take_of_lt yes,List.getElem?_ofFn,i.isLt,dif_pos,yes,if_true]
  · simp [banks,yes,List.getElem?_take_eq_none (Nat.le_of_not_gt yes)]

/-- Read back the initialized banks in declaration order. Offsets and
strides are used for arena placement; execution retains the width,
capacity and variable-width flag of each empty release bank. -/
theorem banks_eq (p : Ports n) (f : Frame n) (ds : List ReleaseDirectory.Bank) (limit : ds.length≤64)
    (len : (PinnedWord.value p.count f).toNat=ds.length)
    (rows : ∀ (i : Fin 64) (b : ReleaseDirectory.Bank), ds[i.val]?=some b →
      (capacity p f i).toNat=b.capacity ∧ (width p f i).toNat=b.width ∧ (stride p f i).toNat=b.stride) :
    banks p f=ds.map ReleaseInterpreter.freshBank := by
  apply List.ext_getElem?
  intro k
  by_cases inside : k<ds.length
  · let i : Fin 64 := ⟨k,by omega⟩
    have member : ds[i.val]? = some ds[k] := List.getElem?_eq_getElem inside
    obtain ⟨capEq,widthEq,strideEq⟩ := rows i ds[k] member
    have flag : (width p f i != stride p f i) = ds[k].variable := by
      rw [ReleaseDirectory.Bank.variable,←widthEq,←strideEq]
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne,ne_eq,BitVec.toNat_inj]
    change (banks p f)[i.val]?=_
    rw [bank_at,if_pos (show i.val<(PinnedWord.value p.count f).toNat by rw [len]; exact inside),
      List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some]
    simp only [emptyBank,ReleaseInterpreter.freshBank,capEq,widthEq,flag]
  · have count : (banks p f).length=ds.length := by simp [banks,len,Nat.min_eq_left limit]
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
    id.val<(PinnedWord.value p.count f).toNat ∧ emptyBank p f id=b := by
  rw [bank_at] at ok
  split at ok
  · exact ⟨by assumption,Option.some.inj ok⟩
  · contradiction

private theorem config_fields (cap width stride : BitVec 32) :
    let z := config cap width stride
    z.getLsbD 0 = true ∧ z.getLsbD 1 = (width != stride) ∧
      z.extractLsb' 2 10 = width.extractLsb' 0 10 ∧ z.extractLsb' 12 64=0 ∧
      z.extractLsb' 76 64= cap.setWidth 64 := by
  simp only [config]; bv_decide

/-- A freshly installed header and the cleared register/occupancy pins
suffice to recover the release machine with all declared banks empty. -/
theorem represents (p : Ports n) (source : Frame n) (cs : Nat) (f : Frame (StoreFrame.size 64 cs))
    (stream : Bytes) (remaining : Nat)
    (configWords : ∀ i, bits ((StoreFrame.bankConfig i cs).get f)=expected p i source)
    (registers : ∀ i, ((StoreFrame.store 64 cs).register i).get f=BankProgram.encodeValue 520 [])
    (empty : ∀ id j, f ((((StoreFrame.store 64 cs).bank id).slots j).pin live)=false)
    (room : ∀ i, i.val<(PinnedWord.value p.count source).toNat →
      0<(capacity p source i).toNat ∧ (capacity p source i).toNat≤cs ∧ (width p source i).toNat≤520) :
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
  have header (i : Fin 64) (inside : i.val<(PinnedWord.value p.count source).toNat) :
      bits ((cfg i).get f)=config (capacity p source i) (width p source i) (stride p source i) := by
    rw [configWords,expected,if_pos inside]; rfl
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
  · rw [nc,header i installed,(config_fields ..).2.2.2.1]; rfl
  · rw [cc,header i installed,(config_fields ..).2.2.2.2]; simp [emptyBank]
    have bound := (capacity p source i).isLt; omega
  · rw [wc,header i installed,(config_fields ..).2.2.1]
    have fits := (room i installed).2.2
    simp [emptyBank,BitVec.extractLsb'_toNat,Nat.mod_eq_of_lt (show (width p source i).toNat<2^10 by omega)]
  · rw [var,header i installed,(config_fields ..).2.1]; rfl
  · exact ⟨by simp [emptyBank],room i installed⟩
  · exact empty i j
  · simp [emptyBank] at inside

end RegScript.NanoBase.FreshBank
