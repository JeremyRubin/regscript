import RegScript.NanoDirectoryRoutine

namespace RegScript.NanoBase.DirectoryMachine
open DirectorySpans (Span)

def spanIndex (idx : Nat) (s : Registers cap) := if h : idx<255 then spanStep ⟨idx,h⟩ s else none

private theorem keeps (i : Nat) (s t : Registers cap) (ok : spanIndex i s=some t) : t.word routines=s.word routines := by
  unfold spanIndex at ok
  split at ok
  · rename_i lo
    unfold spanStep advanceEffect at ok
    dsimp only at ok
    split at ok
    · cases ok
      simp [setNat,DirectoryFile.State.set,show routines≠position by decide,
        sep_small (show routines.val<9 by decide) ⟨i,lo⟩ 0]
    · contradiction
  · contradiction

structure SpanTable (w : ReleaseDirectory.Wire) (s : Registers cap) (first count : Nat) (t : Registers cap)
    (res : List Span × Span) : Prop where
  backing : Input t w
  mainPos : val t position=res.2.start
  mainSize : res.2.size=w.length-val t position
  fixed : DirectoryMachine.fixed t=DirectoryMachine.fixed s
  lengths : ∀ i, lengthAt t i=lengthAt s i
  length : res.1.length=count
  before : ∀ i : Fin 255, i.val<first → beginAt t i=beginAt s i
  spans : ∀ i : Fin 255, first≤i.val → i.val<first+count →
    res.1[i.val-first]?=some ⟨beginAt t i,lengthAt t i⟩

theorem span_table (w : ReleaseDirectory.Wire) (sizes : List Nat) (first : Nat) (s : Registers cap) (input : Input s w)
    (fits : first+sizes.length≤255)
    (encoded : ∀ i : Fin 255, first≤i.val → i.val<first+sizes.length → sizes[i.val-first]?=some (lengthAt s i)) :
    Option.Rel (SpanTable w s first sizes.length)
      ((List.range' first sizes.length).foldlM (fun t n => spanIndex n t) s)
      (DirectorySpans.split w.length (val s position) sizes) := by
  induction sizes generalizing first s with
  | nil => exact .some ⟨input,rfl,rfl,rfl,fun _ => rfl,rfl,fun _ _ => rfl,fun _ lo hi => by simp at hi; omega⟩
  | cons n ns ih =>
    simp only [List.length_cons] at fits encoded ⊢
    have lo : first<255 := by omega
    let i : Fin 255 := ⟨first,lo⟩
    have head := encoded i (Nat.le_refl _) (show first<first+(ns.length+1) from by omega)
    have nEq : lengthAt s i=n := by
      change (n::ns)[first-first]?=some (lengthAt s i) at head
      simpa using head.symm
    let a := s.set (routineRow i 0) (s.word position)
    let cursor := val s position
    have lp : ∀ j : Fin 255, lengthAt a j=lengthAt s j := by
      intro j; simp [a,lengthAt,val,DirectoryFile.State.set,routine_fields]
    have pos : val a position=cursor := by
      simp [a,cursor,val,DirectoryFile.State.set,sep_small (show position.val<9 by decide) i 0]
    have size : val a live=w.length := by
      rw [input.size]; simp [a,val,DirectoryFile.State.set,sep_small (show live.val<9 by decide) i 0]
    have placed : beginAt a i=cursor := by simp [a,cursor,beginAt,val,DirectoryFile.State.set]
    rw [List.range'_succ,List.foldlM_cons,spanIndex,dif_pos lo,DirectorySpans.split]
    change Option.Rel _ ((if val a position+lengthAt a i≤val a live then
      some (setNat a position (val a position+lengthAt a i)) else none).bind _) _
    rw [pos,lp,nEq,size]
    by_cases room : cursor+n≤w.length
    · let t := setNat a position (cursor+n)
      have limit : w.length<2^32 := input.size ▸ (s.word live).isLt
      have pc : val t position=cursor+n := by simp [t,setNat,val,DirectoryFile.State.set,Nat.mod_eq_of_lt (by omega : cursor+n<2^32)]
      have lens (j : Fin 255) : lengthAt t j=lengthAt s j := by
        change ((setNat a position (cursor+n)).word (routineRow j 1)).toNat=_
        simpa only [setNat,DirectoryFile.State.set,Ne.symm (sep_small (show position.val<9 by decide) j 1),if_false] using lp j
      have init (j : Fin 255) : beginAt t j=beginAt a j := by
        simp [t,setNat,beginAt,val,DirectoryFile.State.set,Ne.symm (sep_small (show position.val<9 by decide) j 0)]
      have mem : Input t w := (input.set (sep_small (show live.val<9 by decide) i 0) _).set (by decide : live≠position) _
      have tail := ih (first+1) t mem (by omega) (by
        intro j fj end_
        have off : j.val-first=(j.val-(first+1))+1 := by omega
        have contains := encoded j (by omega) (by omega)
        rw [off,List.getElem?_cons_succ] at contains
        rw [lens]; exact contains)
      rw [pc] at tail
      change Option.Rel _ ((if cursor+n≤w.length then some t else none).bind _) _
      have srcRoom : val s position+n≤w.length := room
      simp only [room,if_true,Option.bind_some,srcRoom,guard,bind]
      have wrap := correspondence (Q:=SpanTable w s first (ns.length+1)) tail
        (fun (rs,last) => (⟨cursor,n⟩::rs,last))
      rw [Option.map_eq_bind] at wrap
      apply wrap
      intro u result agree
      obtain ⟨rs,last⟩ := result
      obtain ⟨back,pos2,extent,params,lengths,len,before,stored⟩ := agree
      have keep : fixed t=fixed s := (fixed_cursor _ _).trans (fixed_routine _ _ _ _)
      refine ⟨back,pos2,extent,params.trans keep,fun j => (lengths j).trans (lens j),congrArg Nat.succ len,?_,?_⟩
      · intro j prior
        have diff : j≠i := fun eq => by have h : j.val=first := congrArg Fin.val eq; omega
        apply (before j (by omega)).trans ((init j).trans ?_)
        simp [a,beginAt,val,DirectoryFile.State.set,routine_fields,diff]
      · intro j low high
        by_cases eq : j.val=first
        · have same : j=i := Fin.ext eq
          subst j
          have at_ := (before i (show first<first+1 from by omega)).trans ((init i).trans placed)
          have size_ := (lengths i).trans ((lens i).trans nEq)
          change (⟨cursor,n⟩::rs)[first-first]? = some ⟨beginAt u i,lengthAt u i⟩
          simp only [Nat.sub_self,List.getElem?_cons_zero,at_,size_]
        · have off : j.val-first=(j.val-(first+1))+1 := by omega
          rw [off,List.getElem?_cons_succ]
          exact stored j (by omega) (by omega)
    · have no : ¬val s position+n≤w.length := room
      simp [room,no,guard,failure]

theorem span_prefix (w : ReleaseDirectory.Wire) (s : Registers cap) (input : Input s w)
    (sizes : List Nat) (len : sizes.length=val s routines) (fit : sizes.length≤min cap 255)
    (encoded : ∀ i : Fin 255, i.val<sizes.length → sizes[i.val]?=some (lengthAt s i)) :
    Option.Rel (SpanTable w s 0 sizes.length)
      (counted routines (min cap 255) (fun i => spanStep (i.castLE (Nat.min_le_right ..))) s)
      (DirectorySpans.split w.length (val s position) sizes) := by
  have entry (i : Fin (min cap 255)) : spanStep (i.castLE (Nat.min_le_right ..)) = spanIndex (cap:=cap) i.val := by
    have h := Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right cap 255)
    funext st; simp only [spanIndex,dif_pos h]; rfl
  rw [show (fun i : Fin (min cap 255) => spanStep (cap:=cap) (i.castLE (Nat.min_le_right ..))) =
    (fun i => spanIndex i.val) from funext entry,counted_prefix _ _ _ _ keeps]
  have count : (s.word routines).toNat=sizes.length := len.symm
  rw [count,if_neg (by omega)]
  exact span_table w sizes 0 s input (by omega) (by simpa using encoded)

end RegScript.NanoBase.DirectoryMachine
