import RegScript.Nano.Admission.ScannedCore
import RegScript.FrameGeometry

set_option maxRecDepth 4096
namespace RegScript.NanoBase.ScannedOperands
open ReleaseControl Wire.CPolicyFrame

inductive Policy (kind : UInt8) (args : Bytes) : Prop where
  | slice (form : ReleaseSliceFields.Form) (fields : ReleaseSliceFields.Fields)
      (kindForm : ReleaseSliceFields.policyForm kind=some form)
      (size : args.length=ReleaseSliceFields.size form)
      (decoded : ReleaseSliceFields.decode form args=some fields)
  | fixed (shape : (format kind).toNat<4) (size : args.length=(format kind).toNat)
  | boundary (lo : 42≤kind.toNat) (hi : kind.toNat≤46)
      (size : args.length=if kind.toNat≤43 then 0 else if kind.toNat=44 then 1 else 2)
  | literal (op : kind=0) (n : Nat) (prefixBytes payload suffix : Bytes)
      (compact : VM.readCompact (prefixBytes++payload++suffix)=some (n,payload++suffix))
      (header : prefixBytes.length=Wire.compactWidth n) (width : payload.length=n) (data : args=prefixBytes++payload)
  | namedCurve (op : kind=35) (id : Fin 2) (data : args=[0,id.val.toUInt8])
  | curve (op : kind=35) (w : UInt8) (fields : Bytes) (positive : 0<w.toNat) (size : fields.length=6*w.toNat) (data : args=w::fields)

private theorem widthTable : ∀ k : UInt8,
    (format k).toNat≤8 ∧ ((format k).toNat=4 → k=0) ∧ ((format k).toNat=6 → k=35) ∧
    (format k).toNat≠7 := by
  have verify : ∀ i : Fin 256, let k := i.val.toUInt8; (format k).toNat≤8 ∧
      ((format k).toNat=4 → k=0) ∧ ((format k).toNat=6 → k=35) ∧ (format k).toNat≠7 := by decide +kernel
  intro k;simpa using verify ⟨k.toNat,k.toNat_lt⟩

private theorem fixedPolicy (n : Nat) (k : UInt8) (xs args rest : Bytes)
    (read : Wire.fixed (1+n) (k::xs)=some (.op args rest)) :
    args=k::xs.take n ∧ n≤xs.length := by
  obtain ⟨rfl,_,fit⟩ := fixed read
  rw [Nat.add_comm 1]
  exact ⟨rfl,by simp only [List.length_cons] at fit;omega⟩

private theorem smallCompact (xs tail : Bytes) (n : Nat) (short : n<253) (read : VM.readCompact xs=some (n,tail)) :
    xs=n.toUInt8::tail := by
  cases xs with
  | nil => contradiction
  | cons b bs =>
    have shape := (Wire.CPolicyFrame.prefix_width b bs tail n read).1
    rw [Wire.compactWidth,if_pos short] at shape
    by_cases low : b<253
    · simp [VM.readCompact,low] at read
      obtain ⟨rfl,rfl⟩ := read
      simp
    · have long : (fieldWidth b).toNat≠0 := by
        unfold fieldWidth;rw [if_neg low];split <;> first | decide | split <;> decide
      omega

private theorem constOperand (k : UInt8) (xs args rest : Bytes) (op : k=0)
    (read : framed 4 k xs=some (.op args rest)) :
    ∃ bytes,args=k::bytes ∧ Policy k bytes := by
  simp only [framed,bind,Option.bind_eq_some_iff] at read
  obtain ⟨⟨n,suffix⟩,parsed,body⟩ := read
  rw [Nat.add_assoc] at body
  obtain ⟨rfl,room⟩ := fixedPolicy (Wire.compactWidth n+n) k xs args rest body
  obtain ⟨pre,width,eq⟩ := Wire.compact_prefix _ _ _ parsed
  subst xs
  have enough : n≤suffix.length := by simp only [List.length_append,width] at room;omega
  have input : (pre++suffix).take (Wire.compactWidth n+n)=pre++suffix.take n := by
    rw [←width,List.take_append];simp [List.take_of_length_le (by omega : pre.length≤pre.length+n)]
  refine ⟨_,rfl,.literal op n pre (suffix.take n) (suffix.drop n) ?_ width (by simp [enough]) input⟩
  simpa only [List.append_assoc,List.take_append_drop] using parsed

private theorem curveOperand (k : UInt8) (xs args rest : Bytes) (op : k=35)
    (read : framed 6 k xs=some (.op args rest)) : ∃ bytes,args=k::bytes ∧ Policy k bytes := by
  cases xs with
  | nil => contradiction
  | cons w desc =>
    by_cases empty : w=0
    · subst w
      simp only [framed,bne_self_eq_false,Bool.false_eq_true,if_false,bind,Option.bind_eq_some_iff] at read
      obtain ⟨⟨id,tail⟩,parsed,shape⟩ := read
      by_cases known : id≤1
      · rw [if_neg (by omega)] at shape
        have wid : Wire.compactWidth id=1 := by rw [Wire.compactWidth,if_pos (by omega)]
        rw [wid] at shape
        rw [smallCompact desc tail id (by omega) parsed] at shape
        obtain ⟨size,_,_⟩ := fixed shape
        exact ⟨[0,id.toUInt8],size,.namedCurve op ⟨id,by omega⟩ rfl⟩
      · rw [if_pos (by omega)] at shape;cases shape
    · have hit : (w != 0)=true := by simp [empty]
      simp only [framed,hit,if_true] at read
      obtain ⟨rfl,_,room⟩ := fixed read
      have enough : 6*w.toNat≤desc.length := by simp only [List.length_cons] at room;omega
      rw [show 2+6*w.toNat=6*w.toNat+2 by omega]
      exact ⟨_,rfl,.curve op w (desc.take (6*w.toNat)) (by by_cases zero : w.toNat=0;exact (empty (UInt8.toNat_inj.mp zero)).elim;omega) (by simp [enough]) rfl⟩

theorem policyOperands (h k : UInt8) (input args rest : Bytes) (read : ReleaseControl.policy h k input=some (.op args rest)) :
    ∃ bytes,args=k::bytes ∧ Policy k bytes ∧ ((42≤k.toNat ∧ k.toNat≤46) ∨ h=176 ∨ requiresZero k=false) := by
  unfold ReleaseControl.policy at read
  split at read
  · rename_i form tag
    obtain ⟨raw,_,fields,eq,_,size,decoded⟩ := ReleaseSliceFields.operands read
    cases eq
    have free : ∀ i : Fin 256, (ReleaseSliceFields.policyForm i.val.toUInt8).isSome →
        requiresZero i.val.toUInt8 = false := by decide +kernel
    exact ⟨raw,rfl,.slice form fields tag size decoded,.inr (.inr
      (by simpa using free k.toFin (by simp [tag])))⟩
  split at read
  · rename_i span
    simp only [Bool.and_eq_true,decide_eq_true_eq] at span
    let count := if k.toNat≤43 then 0 else if k.toNat=44 then 1 else 2
    have extent : (if k.toNat≤43 then 1 else if k.toNat=44 then 2 else 3)=1+count := by
      dsimp [count];split <;> first | rfl | split <;> rfl
    rw [extent] at read
    obtain ⟨eq,inside⟩ := fixedPolicy _ _ _ _ _ read
    exact ⟨_,eq,.boundary span.1 span.2 (by simp [inside,count]),.inl span⟩
  · rw [Wire.CPolicyFrame.frame_eq] at read
    split at read <;> try (cases read;done)
    rename_i valid
    have dst : h=176 ∨ requiresZero k=false := by
      by_cases same : h=176
      · exact .inl same
      · cases req : requiresZero k with
        | false => exact .inr rfl
        | true => simp [same,req] at valid
    suffices ∃ bytes,args=k::bytes ∧ Policy k bytes by
      obtain ⟨bytes,eq,form⟩ := this;exact ⟨bytes,eq,form,.inr dst⟩
    let fmt := (format k).toNat
    have table := widthTable k
    have shape : fmt<4 ∨ fmt=4 ∨ fmt=5 ∨ fmt=6 ∨ fmt=7 ∨ fmt=8 := by dsimp [fmt];omega
    rcases shape with small|const_|branch|curve|site|success
    · have isFixed : ∀ n,n<4 → framed n k input=Wire.fixed (1+n) (k::input) := by
        intro n bound;have choices : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
        rcases choices with rfl|rfl|rfl|rfl <;> rfl
      rw [isFixed _ small] at read
      obtain ⟨eq,inside⟩ := fixedPolicy _ _ _ _ _ read
      exact ⟨_,eq,.fixed small (by simp [inside];rfl)⟩
    · exact constOperand k input args rest (table.2.1 const_) (const_ ▸ read)
    · change framed fmt k input=some _ at read;rw [branch] at read
      simp only [framed,bind] at read
      split at read <;> first | contradiction | simp [Option.bind_eq_some_iff] at read
    · exact curveOperand k input args rest (table.2.2.1 curve) (curve ▸ read)
    · exact (table.2.2.2 site).elim
    · change framed fmt k input=some _ at read;rw [success] at read;cases read

end RegScript.NanoBase.ScannedOperands
