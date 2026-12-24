import RegScript.Nano.Directory.BankTable

namespace RegScript.NanoBase.DirectoryMachine

abbrev lengthAt (s : Registers cap) (i : Fin 255) := val s (routineRow i 1)
abbrev beginAt (s : Registers cap) (i : Fin 255) := val s (routineRow i 0)

structure Fixed where
  banks : BitVec 32
  routines : BitVec 32
  arena : BitVec 32
  slots : Fin 64 → ReleaseDirectory.Bank

def fixed (s : Registers cap) : Fixed := ⟨s.word banks,s.word routines,s.word arena,descriptorAt s⟩

theorem routine_low (i : Fin 255) (field : Fin 2) : 329≤(routineRow i field).val := by
  show 329≤9+5*64+2*i.val+field.val; omega

theorem routine_fields {i j : Fin 255} {c d : Fin 2} : routineRow i c=routineRow j d ↔ i=j ∧ c=d := by
  constructor
  · intro eq; have h := congrArg Fin.val eq; have := c.isLt; have := d.isLt
    change 9+5*64+2*i.val+c.val=9+5*64+2*j.val+d.val at h
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem sep_small (small : q.val<9) (i : Fin 255) (field : Fin 2) : q≠routineRow i field := by
  intro eq; have h := routine_low i field; rw [←eq] at h; omega

private theorem bank_high (i : Fin 64) (c : Fin 5) : (bankRow i c).val<329 := by
  have := i.isLt; have := c.isLt; show 9+5*i.val+c.val<329; omega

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

def metadata (s : Registers cap) (i : Fin 255) := (val s (arityRow i),val s (returnsRow i))

def routineAt (s : Registers cap) (i : Fin 255) : ReleaseDirectory.Descriptor :=
  ⟨lengthAt s i,(metadata s i).1,(metadata s i).2⟩

@[simp] theorem arity_sep (i j : Fin 255) (k : Fin 2) : arityRow i ≠ routineRow j k := by
  intro h; have := congrArg Fin.val h; have := j.isLt; have := k.isLt
  simp only [arityRow,routineRow] at *; omega
@[simp] theorem returns_sep (i j : Fin 255) (k : Fin 2) : returnsRow i ≠ routineRow j k := by
  intro h; have := congrArg Fin.val h; have := j.isLt; have := k.isLt
  simp only [returnsRow,routineRow] at *; omega
@[simp] theorem arity_returns (i j : Fin 255) : arityRow i ≠ returnsRow j := by
  intro h; have := congrArg Fin.val h; have := i.isLt
  simp only [arityRow,returnsRow] at *; omega
@[simp] theorem arity_pos (i : Fin 255) : arityRow i ≠ position := by
  intro h; have := congrArg Fin.val h; simp [arityRow,position] at this; omega
@[simp] theorem returns_pos (i : Fin 255) : returnsRow i ≠ position := by
  intro h; have := congrArg Fin.val h; simp [returnsRow,position] at this; omega
@[simp] theorem arity_eq {i j : Fin 255} : arityRow i = arityRow j ↔ i=j := by
  simp [arityRow,Fin.ext_iff]
@[simp] theorem returns_eq {i j : Fin 255} : returnsRow i = returnsRow j ↔ i=j := by
  simp [returnsRow,Fin.ext_iff]

private theorem arity_small {r : Row} (h : r.val < 329) (i : Fin 255) : r ≠ arityRow i := by
  intro eq; rw [eq] at h; simp [arityRow] at h; omega
private theorem returns_small {r : Row} (h : r.val < 329) (i : Fin 255) : r ≠ returnsRow i := by
  intro eq; rw [eq] at h; simp [returnsRow] at h; omega

private theorem fixed_arity (s : Registers cap) (i : Fin 255) (v : BitVec 32) :
    fixed (s.set (arityRow i) v) = fixed s :=
  fixed_set s _ v (arity_small (by decide) _) (arity_small (by decide) _) (arity_small (by decide) _)
    (fun j k => arity_small (bank_high j k) _)

private theorem fixed_returns (s : Registers cap) (i : Fin 255) (v : BitVec 32) :
    fixed (s.set (returnsRow i) v) = fixed s :=
  fixed_set s _ v (returns_small (by decide) _) (returns_small (by decide) _) (returns_small (by decide) _)
    (fun j k => returns_small (bank_high j k) _)

def sizeIndex (idx : Nat) (s : Registers cap) := if h : idx<255 then sizeStep ⟨idx,h⟩ s else none

private theorem keeps (i : Nat) (s t : Registers cap) (ok : sizeIndex i s=some t) : t.word routines = s.word routines := by
  unfold sizeIndex at ok
  split at ok <;> try contradiction
  simp only [sizeStep,fieldStep,look,signatureEffect,bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
  obtain ⟨_,⟨_,_,rfl⟩,_,looked,_,⟨_,_,rfl⟩,last⟩ := ok
  split at looked <;> try contradiction
  cases looked; cases last
  exact congrArg Fixed.routines (show fixed _=fixed s from by
    simp only [putSignature,setNat,fixed_cursor,fixed_routine,fixed_arity,fixed_returns])

structure Item (w : ReleaseDirectory.Wire) (s : Registers cap) (i : Fin 255) (t : Registers cap)
    (res : ReleaseDirectory.Descriptor × Nat) : Prop where
  backing : Input t w
  cursor : val t position=res.2
  parameters : fixed t=fixed s
  current : routineAt t i=res.1
  prior : ∀ j, j≠i → routineAt t j=routineAt s j

private theorem parsed (i : Fin 255) (s : Registers cap) (w : ReleaseDirectory.Wire) (input : Input s w) :
    Option.Rel (Item w s i) (sizeStep i s) (DirectoryPosition.item w (val s position)) := by
  rw [sizeStep,field_source _ input,DirectoryPosition.item]
  cases read : DirectoryPosition.read w (val s position) with
  | none => exact .none
  | some pair =>
    obtain ⟨field,p⟩ := pair
    obtain ⟨_,limit,small⟩ := DirectoryPosition.read_limits _ _ _ _ read
    have sized : w.length<2^32 := input.size ▸ (s.word live).isLt
    have storage : w.length≤cap := input.size ▸ input.fit
    let a := setNat (setNat s (routineRow i 1) field) position p
    have pos : val a position=p := by simp [a,val,setNat,DirectoryFile.State.set,Nat.mod_eq_of_lt (by omega : p<2^32)]
    let bs := s.bytes.toList.drop p
    let v := DirectorySignature.window bs
    let b := a.set (arityRow i) v
    let c := b.set (returnsRow i) (b.word live-b.word position)
    have lookEq : look a (arityRow i)=some b := by
      simp only [look,show (a.word position).toNat=p from pos,if_pos (by omega : p<cap+1)]
      rfl
    have ai : Input a w := (input.set (sep_small (show live.val<9 by decide) i 1) _).set (by decide : live≠position) _
    have bi : Input b w := ai.set (arity_small (by decide) i) _
    have ci : Input c w := bi.set (returns_small (by decide) i) _
    have bp : val b position=p := by simpa [b,val,DirectoryFile.State.set,Ne.symm (arity_pos i)] using pos
    have cv : val c (routineRow i 1)=field := by
      simp [c,b,a,val,setNat,DirectoryFile.State.set,Ne.symm (returns_sep i i 1),Ne.symm (arity_sep i i 1),
        Ne.symm (sep_small (show position.val<9 by decide) i 1),Nat.mod_eq_of_lt small]
    have win : c.word (arityRow i) = v := by simp [c,b,DirectoryFile.State.set]
    have avail : val c (returnsRow i)=w.length-p := by
      simp only [c,val,DirectoryFile.State.set,if_true]
      rw [BitVec.toNat_sub_of_le (show val b position≤val b live from by rw [bp,←bi.size];exact limit)]
      change val b live-val b position=_; rw [←bi.size,bp]
    have data : ((bs.take (w.length-p)).map UInt8.toFin) = w.drop p := by
      conv => rhs; rw [←input.data]
      simp only [bs,input.size,wire,←List.map_drop,List.drop_take]
    have ref := DirectorySignature.parse_take field bs (w.length-p) (by simp [bs]; omega)
    rw [data] at ref
    have raw : DirectorySignature.parse (c.word (routineRow i 1)).toNat (c.word (arityRow i)).toNat
        (c.word (returnsRow i)).toNat = DirectorySignature.parse field v.toNat (w.length-p) := by
      unfold val at cv avail
      rw [cv,win,avail]
    unfold a at lookEq
    simp only [Option.map_some,bind,Option.bind_some,lookEq]
    change Option.Rel _ ((signatureEffect i c).bind _) _
    rw [signatureEffect,raw,show v=DirectorySignature.window bs from rfl,ref]
    cases done : DirectorySpans.extension field (w.drop p) with
    | none => exact .none
    | some pair =>
      obtain ⟨d,tail⟩ := pair
      let extra := w.length-p-tail.length
      let u := putSignature i c d extra
      let t := u.set position (u.word position+u.word (routineRow i 0))
      rw [done] at ref
      obtain ⟨dl,da,dr,ex⟩ := DirectorySignature.bounds (d:=d) (extra:=extra) small ref
      have tailLen := (DirectorySpans.extension_suffix done).length_le
      rw [List.length_drop] at tailLen
      have pc : val u position=p := by
        simpa [u,c,putSignature,setNat,val,DirectoryFile.State.set,Ne.symm (returns_pos i),Ne.symm (arity_pos i),
          sep_small (show position.val<9 by decide)] using bp
      have ex' : val u (routineRow i 0)=extra := by
        simp [u,putSignature,setNat,val,DirectoryFile.State.set,Nat.mod_eq_of_lt (by omega : extra<2^32)]
      have backing : Input t w :=
        ((((ci.set (sep_small (show live.val<9 by decide) i 1) _).set (arity_small (by decide) i) _).set
          (returns_small (by decide) i) _).set (sep_small (show live.val<9 by decide) i 0) _).set
          (by decide : live≠position) _
      refine .some (show Item w s i t (d,w.length-tail.length) from ⟨backing,?_,?_,?_,?_⟩)
      · change (u.word position+u.word (routineRow i 0)).toNat=w.length-tail.length
        unfold val at pc ex'
        rw [BitVec.toNat_add,pc,ex',Nat.mod_eq_of_lt (by omega)]
        unfold extra; omega
      · simp only [t,u,c,b,a,putSignature,setNat,fixed_cursor,fixed_routine,fixed_arity,fixed_returns]
      · cases d
        simp [routineAt,metadata,lengthAt,t,u,putSignature,setNat,val,DirectoryFile.State.set,routine_fields,
          Ne.symm (returns_sep i i 1),Ne.symm (arity_sep i i 1),Ne.symm (sep_small (show position.val<9 by decide) i 1),
          Nat.mod_eq_of_lt dl,Nat.mod_eq_of_lt da,Nat.mod_eq_of_lt dr]
      · intro j diff
        simp [routineAt,metadata,lengthAt,t,u,c,b,a,putSignature,setNat,val,DirectoryFile.State.set,routine_fields,
          diff,Ne.symm (returns_sep i j 1),Ne.symm (arity_sep i j 1),Ne.symm (arity_returns i j),
          Ne.symm (sep_small (show position.val<9 by decide) j 1)]

theorem follow {a : Option α} {b : Option β} {P : α → β → Prop} {Q : γ → δ → Prop}
    (same : Option.Rel P a b) (f : α → Option γ) (g : β → Option δ)
    (next : ∀ x y, a=some x → b=some y → P x y → Option.Rel Q (f x) (g y)) :
    Option.Rel Q (a.bind f) (b.bind g) := by
  cases h : a with
  | none => cases j : b with
    | none => exact .none
    | some y => rw [h,j] at same; cases same
  | some x => cases j : b with
    | none => rw [h,j] at same; cases same
    | some y => exact next _ _ h j (by rw [h,j] at same; exact Option.rel_some_some.mp same)

structure SizeTable (w : ReleaseDirectory.Wire) (s : Registers cap) (first k : Nat) (t : Registers cap)
    (res : List ReleaseDirectory.Descriptor × Nat) : Prop where
  backing : Input t w
  cursor : val t position=res.2
  parameters : fixed t=fixed s
  length : res.1.length=k
  before : ∀ i : Fin 255, i.val<first → routineAt t i=routineAt s i
  rows : ∀ i : Fin 255, first≤i.val → i.val<first+k → res.1[i.val-first]?=some (routineAt t i)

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
    rw [List.range'_succ,List.foldlM_cons,sizeIndex,dif_pos lo,DirectoryPosition.sizes]
    apply follow (parsed i s w input)
    intro t pair _ _ done
    obtain ⟨n,next⟩ := pair
    obtain ⟨valid,pc,keep,counted,other⟩ := done
    have tail := ih (first+1) t valid (by omega)
    rw [pc] at tail
    simp only [bind]
    have wrap := correspondence (Q:=SizeTable w s first (k+1)) tail (fun (ns,pos) => (n::ns,pos))
    rw [Option.map_eq_bind] at wrap
    apply wrap
    intro u pair agree
    obtain ⟨ns,endPos⟩ := pair
    obtain ⟨back,pc2,params,len,before,stored⟩ := agree
    refine ⟨back,pc2,params.trans keep,congrArg Nat.succ len,?_,?_⟩
    · intro j prior
      have diff : j≠i := fun eq => by have := congrArg Fin.val eq; change j.val=first at this; omega
      exact (before j (by omega)).trans (other j diff)
    · intro j low high
      by_cases eq : j.val=first
      · have same : j=i := Fin.ext eq
        subst j
        have at_ := before i (show i.val<first+1 from by dsimp [i]; omega)
        change (n::ns)[first-first]? = some (routineAt u i)
        simpa only [Nat.sub_self,List.getElem?_cons_zero] using congrArg some (at_.trans counted).symm
      · have off : j.val-first=(j.val-(first+1))+1 := by omega
        rw [off,List.getElem?_cons_succ]
        exact stored j (by omega) (by omega)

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
