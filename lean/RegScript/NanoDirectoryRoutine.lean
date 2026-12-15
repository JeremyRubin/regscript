import RegScript.NanoDirectoryBankTable

namespace RegScript.NanoBase.DirectoryMachine

abbrev lengthAt (s : Registers cap) (i : Fin 255) := val s (routineRow i 1)
abbrev beginAt (s : Registers cap) (i : Fin 255) := val s (routineRow i 0)

structure Fixed where
  banks : BitVec 32
  routines : BitVec 32
  arena : BitVec 32
  slots : Fin 64 → ReleaseDirectory.Bank

def fixed (s : Registers cap) : Fixed := ⟨s.word banks,s.word routines,s.word arena,descriptorAt s⟩

theorem routine_low (i : Fin 255) (field : Fin 2) : 265≤(routineRow i field).val := by
  show 265≤9+4*64+2*i.val+field.val; omega

theorem routine_fields {i j : Fin 255} {c d : Fin 2} : routineRow i c=routineRow j d ↔ i=j ∧ c=d := by
  constructor
  · intro eq; have h := congrArg Fin.val eq; have := c.isLt; have := d.isLt
    change 9+4*64+2*i.val+c.val=9+4*64+2*j.val+d.val at h
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem sep_small (small : q.val<9) (i : Fin 255) (field : Fin 2) : q≠routineRow i field := by
  intro eq; have h := routine_low i field; rw [←eq] at h; omega

private theorem bank_high (i : Fin 64) (c : Fin 4) : (bankRow i c).val<265 := by
  have := i.isLt; have := c.isLt; show 9+4*i.val+c.val<265; omega

theorem fixed_set (s : Registers cap) (r : Row) (v : BitVec 32) (bank : banks≠r) (fn : routines≠r)
    (used : arena≠r) (slots : ∀ i c,bankRow i c≠r) : fixed (s.set r v)=fixed s := by
  have same : descriptorAt (s.set r v) = descriptorAt s := by
    funext i
    simp only [descriptorAt,val,DirectoryFile.State.set,slots,if_false]
  unfold fixed
  rw [same]
  simp only [DirectoryFile.State.set,bank,fn,used,if_false]

theorem fixed_routine (s : Registers cap) (i : Fin 255) (field : Fin 2) (v : BitVec 32) :
    fixed (s.set (routineRow i field) v)=fixed s :=
  fixed_set s _ v (sep_small (show banks.val<9 by decide) i field) (sep_small (show routines.val<9 by decide) i field) (sep_small (show arena.val<9 by decide) i field)
    fun j c eq => by have h := bank_high j c; rw [eq] at h; have := routine_low i field; omega

theorem fixed_cursor (s : Registers cap) (v : BitVec 32) : fixed (s.set position v)=fixed s :=
  fixed_set s _ v (by decide) (by decide) (by decide)
    fun j c eq => by have h := congrArg Fin.val eq; simp [bankRow,position] at h; omega

def sizeIndex (idx : Nat) (s : Registers cap) := if h : idx<255 then sizeStep ⟨idx,h⟩ s else none

private theorem keeps (i : Nat) (s t : Registers cap) (ok : sizeIndex i s=some t) : t.word routines = s.word routines := by
  unfold sizeIndex at ok
  split at ok
  · rename_i lo
    simp only [sizeStep,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨tmp,read,if_⟩ := ok
    split at if_
    · cases if_; exact field_preserves _ _ _ _ read (sep_small (show routines.val<9 by decide) ⟨i,lo⟩ 1) (by decide)
    · contradiction
  · contradiction

structure SizeTable (w : ReleaseDirectory.Wire) (s : Registers cap) (first k : Nat) (t : Registers cap)
    (res : List Nat × Nat) : Prop where
  backing : Input t w
  cursor : val t position=res.2
  parameters : fixed t=fixed s
  length : res.1.length=k
  before : ∀ i : Fin 255, i.val<first → lengthAt t i=lengthAt s i
  rows : ∀ i : Fin 255, first≤i.val → i.val<first+k → res.1[i.val-first]?=some (lengthAt t i)

theorem size_table (w : ReleaseDirectory.Wire) (k first : Nat) (s : Registers cap) (input : Input s w)
    (fits : first+k≤255) :
    Option.Rel (SizeTable w s first k)
      ((List.range' first k).foldlM (fun t n => sizeIndex n t) s)
      (DirectoryPosition.sizes w k (val s position)) := by
  induction k generalizing first s with
  | zero =>
    exact .some ⟨input,rfl,rfl,rfl,fun _ _ => rfl,fun _ lo hi => by omega⟩
  | succ k ih =>
    have lo : first<255 := by omega
    let i : Fin 255 := ⟨first,lo⟩
    rw [List.range'_succ,List.foldlM_cons,sizeIndex,dif_pos lo,sizeStep,field_source _ input,DirectoryPosition.sizes]
    cases read : DirectoryPosition.read w (val s position) with
    | none => exact .none
    | some p =>
      obtain ⟨n,next⟩ := p
      obtain ⟨_,limit,small⟩ := DirectoryPosition.read_limits _ _ _ _ read
      have sized : w.length<2^32 := input.size ▸ (s.word live).isLt
      have nc : next<2^32 := by omega
      let t := setNat (setNat s (routineRow i 1) n) position next
      have counted : lengthAt t i=n := by
        simp [t,setNat,lengthAt,val,DirectoryFile.State.set,Ne.symm (sep_small (show position.val<9 by decide) i 1),Nat.mod_eq_of_lt small]
      have pc : val t position=next := by simp [t,setNat,val,DirectoryFile.State.set,Nat.mod_eq_of_lt nc]
      have keep : fixed t=fixed s := (fixed_cursor _ _).trans (fixed_routine _ _ _ _)
      have valid : Input t w := (input.set (sep_small (show live.val<9 by decide) i 1) _).set (by decide : live≠position) _
      change Option.Rel _ (((if 0<lengthAt t i then some t else none)).bind _) _
      rw [counted]
      by_cases positive : n>0
      · have tail := ih (first+1) t valid (by omega)
        rw [pc] at tail
        simp only [positive,if_true,Option.bind_some,bind,guard] 
        have wrap := correspondence (Q:=SizeTable w s first (k+1)) tail (fun (ns,pos) => (n::ns,pos))
        rw [Option.map_eq_bind] at wrap
        apply wrap
        intro u pair agree
        obtain ⟨ns,endPos⟩ := pair
        obtain ⟨back,pc2,params,len,before,stored⟩ := agree
        refine ⟨back,pc2,params.trans keep,congrArg Nat.succ len,?_,?_⟩
        · intro j prior
          have diff : j≠i := fun eq => by have := congrArg Fin.val eq; change j.val=first at this; omega
          apply (before j (by omega)).trans
          simp [t,setNat,lengthAt,val,DirectoryFile.State.set,routine_fields,diff,
            Ne.symm (sep_small (show position.val<9 by decide) j 1)]
        · intro j low high
          by_cases eq : j.val=first
          · have same : j=i := Fin.ext eq
            subst j
            have at_ := before i (show i.val<first+1 from by dsimp [i]; omega)
            change (n::ns)[first-first]? = some (lengthAt u i)
            simpa only [Nat.sub_self,List.getElem?_cons_zero] using congrArg some (at_.trans counted).symm
          · have off : j.val-first=(j.val-(first+1))+1 := by omega
            rw [off,List.getElem?_cons_succ]
            exact stored j (by omega) (by omega)
      · simp [positive,guard,failure]

theorem size_prefix (w : ReleaseDirectory.Wire) (s : Registers cap) (input : Input s w)
    (start : val s position≤w.length) :
    let bound := min cap 255
    Option.Rel (SizeTable w s 0 (val s routines))
      (counted routines bound (fun i => sizeStep (i.castLE (Nat.min_le_right ..))) s)
      (if val s routines≤255 then DirectoryPosition.sizes w (val s routines) (val s position) else none) := by
  let bound := min cap 255
  have entry (i : Fin bound) : sizeStep (i.castLE (Nat.min_le_right ..)) = sizeIndex (cap:=cap) i.val := by
    have h := Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right cap 255)
    funext st; simp only [sizeIndex,dif_pos h]; rfl
  dsimp only
  rw [show (fun i : Fin bound => sizeStep (cap:=cap) (i.castLE (Nat.min_le_right ..))) =
    (fun i => sizeIndex i.val) from funext entry,counted_prefix _ _ _ _ keeps]
  by_cases over : bound<val s routines
  · rw [if_pos over]
    by_cases legal : val s routines≤255
    · rw [if_pos legal]
      cases outcome : DirectoryPosition.sizes w (val s routines) (val s position) with
      | none => exact .none
      | some p =>
        obtain ⟨ns,last⟩ := p
        have bytes := DirectoryPosition.sizes_space _ _ _ _ _ outcome
        have stop := DirectoryPosition.sizes_bound _ _ _ _ _ outcome start
        have same := input.size; have small := input.fit
        dsimp [bound] at over
        omega
    · rw [if_neg legal]; exact .none
  · have ok : val s routines≤255 := by dsimp [bound] at over; omega
    rw [if_neg over,if_pos ok]; exact size_table w _ 0 s input (by omega)

end RegScript.NanoBase.DirectoryMachine
