import RegScript.CSource.Header.EffectScan
import RegScript.Nano.Admission.ScannedCore
import RegScript.CompactOperand

set_option maxRecDepth 4096
namespace RegScript.NanoBase.ScannedOperands
open ReleaseControl Wire.CPolicyFrame

inductive Policy (kind : UInt8) (args : Bytes) : Prop where
  | slice (form : ReleaseSliceFields.Form) (fields : ReleaseSliceFields.Fields)
      (kindForm : ReleaseSliceFields.policyForm kind=some form)
      (size : args.length=ReleaseSliceFields.size form)
      (decoded : ReleaseSliceFields.decode form args=some fields)
  | product (ordinary : ReleaseSliceFields.policyForm kind=none) (selected : ReleaseProduct.handles kind=true)
      (size : args.length=if kind=12 then 5 else 2)
  | fixed (ordinary : ReleaseSliceFields.policyForm kind=none) (plain : ReleaseProduct.handles kind=false) (shape : (format kind).toNat<4) (size : args.length=(format kind).toNat)
  | boundary (lo : 42≤kind.toNat) (hi : kind.toNat≤46)
      (size : args.length=if kind.toNat≤43 then 0 else if kind.toNat=44 then 1 else 2)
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
        rw [Wire.smallCompact desc tail id (by omega) parsed] at shape
        obtain ⟨size,_,_⟩ := fixed shape
        exact ⟨[0,id.toUInt8],size,.namedCurve op ⟨id,by omega⟩ rfl⟩
      · rw [if_pos (by omega)] at shape;cases shape
    · have hit : (w != 0)=true := by simp [empty]
      simp only [framed,hit,if_true] at read
      obtain ⟨rfl,_,room⟩ := fixed read
      have enough : 6*w.toNat≤desc.length := by simp only [List.length_cons] at room;omega
      rw [show 2+6*w.toNat=6*w.toNat+2 by omega]
      exact ⟨_,rfl,.curve op w (desc.take (6*w.toNat)) (by by_cases zero : w.toNat=0;exact (empty (UInt8.toNat_inj.mp zero)).elim;omega) (by simp [enough]) rfl⟩

theorem effectOperands (h : UInt8) (input args rest : Bytes)
    (read : ReleaseEffectFields.control h input=some (.op args rest)) :
    ∃ k, ReleaseEffectFields.kind h=some k ∧
      ((k≠35 ∧ args.length=1) ∨ (k=35 ∧ Policy k args)) := by
  unfold ReleaseEffectFields.control at read
  split at read
  · cases read
  rename_i k hit
  refine ⟨k,hit,?_⟩
  by_cases curve : k=35
  · subst k
    obtain ⟨raw,parsed,rfl⟩ := CSource.HeaderEffects.curveOperands read
    obtain ⟨bytes,rfl,form⟩ := curveOperand 35 input raw rest rfl parsed
    exact .inr ⟨rfl,form⟩
  · unfold ReleaseEffectFields.frame at read
    rw [if_pos curve] at read
    exact .inl ⟨curve,(fixed read).2.1⟩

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
  rename_i _ absent
  have ordinary : ReleaseSliceFields.policyForm k=none := by
    cases tag : ReleaseSliceFields.policyForm k with
    | none => rfl
    | some form => exact (absent form tag).elim
  split at read
  · rename_i selected
    obtain ⟨eq,inside⟩ := fixedPolicy _ _ _ _ _ read
    have free : ∀ i : Fin 256, ReleaseProduct.handles i.val.toUInt8=true →
        requiresZero i.val.toUInt8=false := by decide +kernel
    exact ⟨_,eq,.product ordinary selected (by simp [inside]),.inr (.inr
      (by simpa using free k.toFin (by simpa using selected)))⟩
  rename_i noProduct
  have plain : ReleaseProduct.handles k=false := by simpa using noProduct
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
      exact ⟨_,eq,.fixed ordinary plain small (by simp [inside];rfl)⟩
    · have zero := table.2.1 const_
      subst k
      contradiction
    · change framed fmt k input=some _ at read;rw [branch] at read
      simp only [framed,bind] at read
      split at read <;> first | contradiction | simp [Option.bind_eq_some_iff] at read
    · exact curveOperand k input args rest (table.2.2.1 curve) (curve ▸ read)
    · exact (table.2.2.2 site).elim
    · change framed fmt k input=some _ at read;rw [success] at read;cases read

end RegScript.NanoBase.ScannedOperands
