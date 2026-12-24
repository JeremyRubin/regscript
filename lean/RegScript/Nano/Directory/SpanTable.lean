import RegScript.Nano.Directory.Routine

namespace RegScript.NanoBase.DirectoryMachine
open DirectorySpans (Span)

def spanIndex (idx : Nat) (s : Registers cap) := if h : idx<255 then spanStep ⟨idx,h⟩ s else none

def rowSpan (s : Registers cap) (i : Fin 255) : Span := ⟨beginAt s i,lengthAt s i⟩

private def previous (s : Registers cap) (first : Nat) : Option Span :=
  if first=0 then none else if h : first-1<255 then some (rowSpan s ⟨first-1,h⟩) else none

private theorem keeps (i : Nat) (s t : Registers cap) (ok : spanIndex i s=some t) : t.word routines=s.word routines := by
  unfold spanIndex at ok
  split at ok <;> try contradiction
  rename_i lo
  rw [spanStep_eq] at ok
  split at ok
  · unfold advanceEffect at ok
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    simp [setNat,DirectoryFile.State.set,show routines≠position by decide,
      sep_small (show routines.val<9 by decide) ⟨i,lo⟩ 0]
  · split at ok <;> try contradiction
    cases ok
    simp [DirectoryFile.State.set,sep_small (show routines.val<9 by decide)]

private theorem preservesMetadata (i : Fin 255) (s t : Registers cap) (ok : spanStep i s=some t)
    (j : Fin 255) : metadata t j=metadata s j := by
  rw [spanStep_eq] at ok
  split at ok
  · simp only [advanceEffect] at ok
    split at ok <;> try contradiction
    cases ok
    simp [metadata,setNat,val,DirectoryFile.State.set]
  · split at ok <;> try contradiction
    cases ok
    simp [metadata,val,DirectoryFile.State.set]

structure SpanTable (w : ReleaseDirectory.Wire) (s : Registers cap) (first count : Nat) (t : Registers cap)
    (res : List Span × Span) : Prop where
  backing : Input t w
  mainPos : val t position=res.2.start
  mainSize : res.2.size=w.length-val t position
  fixed : DirectoryMachine.fixed t=DirectoryMachine.fixed s
  metadata : ∀ i, DirectoryMachine.metadata t i=DirectoryMachine.metadata s i
  length : res.1.length=count
  before : ∀ i : Fin 255, i.val<first → rowSpan t i=rowSpan s i
  spans : ∀ i : Fin 255, first≤i.val → i.val<first+count →
    res.1[i.val-first]?=some (rowSpan t i)

private theorem span_table (w : ReleaseDirectory.Wire) (sizes : List Nat) (first : Nat) (s : Registers cap) (input : Input s w)
    (cursor : val s position≤w.length) (fits : first+sizes.length≤255)
    (encoded : ∀ i : Fin 255, first≤i.val → i.val<first+sizes.length → sizes[i.val-first]?=some (lengthAt s i)) :
    Option.Rel (SpanTable w s first sizes.length)
      ((List.range' first sizes.length).foldlM (fun t n => spanIndex n t) s)
      (DirectorySpans.split w.length (val s position) sizes (previous s first)) := by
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
    rw [List.range'_succ,List.foldlM_cons,spanIndex,dif_pos lo,DirectorySpans.split]
    have finish (t : Registers cap) (span : Span) (mem : Input t w) (pc : val t position=val s position+n)
        (room : val s position+n≤w.length) (keep : fixed t=fixed s)
        (placed : rowSpan t i=span) (other : ∀ j, j≠i → rowSpan t j=rowSpan s j)
        (ran : spanStep i s=some t)
        (chosen : ReleaseDirectory.inheritBody n (previous s first) ⟨val s position,n⟩=some span) :
        Option.Rel (SpanTable w s first (ns.length+1))
          ((spanStep i s).bind (fun u => (List.range' (first+1) ns.length).foldlM (fun t k => spanIndex k t) u))
          (DirectorySpans.split w.length (val s position) (n::ns) (previous s first)) := by
      rw [DirectorySpans.split]
      rw [ran]
      simp only [guard,room,if_true,bind,Option.bind_some,chosen]
      have tail := ih (first+1) t mem (pc ▸ room) (by omega) (by
        intro j fj end_
        have off : j.val-first=(j.val-(first+1))+1 := by omega
        have contains := encoded j (by omega) (by omega)
        rw [off,List.getElem?_cons_succ] at contains
        have diff : j≠i := fun eq => by have h : j.val=first := congrArg Fin.val eq; omega
        rw [show lengthAt t j=lengthAt s j from congrArg Span.size (other j diff)]
        exact contains)
      have prev : previous t (first+1)=some span := by simpa [previous,lo,i] using congrArg some placed
      rw [pc,prev] at tail
      have wrap := correspondence (Q:=SpanTable w s first (ns.length+1)) tail
        (fun (rs,last) => (span::rs,last))
      rw [Option.map_eq_bind] at wrap
      apply wrap
      intro u result agree
      obtain ⟨rs,last⟩ := result
      obtain ⟨back,pos2,extent,params,ret,len,before,stored⟩ := agree
      refine ⟨back,pos2,extent,params.trans keep,fun j => (ret j).trans (preservesMetadata i s t ran j),congrArg Nat.succ len,?_,?_⟩
      · intro j prior
        have diff : j≠i := fun eq => by have h : j.val=first := congrArg Fin.val eq; omega
        exact (before j (by omega)).trans (other j diff)
      · intro j low high
        by_cases eq : j.val=first
        · have same : j=i := Fin.ext eq
          subst j
          have at_ := (before i (show first<first+1 from by omega)).trans placed
          change (span::rs)[first-first]? = some (rowSpan u i)
          simp [at_]
        · have off : j.val-first=(j.val-(first+1))+1 := by omega
          rw [off,List.getElem?_cons_succ]
          exact stored j (by omega) (by omega)
    by_cases zero : n=0
    · subst zero
      by_cases firstZero : first=0
      · subst first
        have empty : (s.word (routineRow 0 1)).toNat=0 := nEq
        simp [spanStep_eq,empty,previous,ReleaseDirectory.inheritBody,guard,cursor]
      · let j : Fin 255 := ⟨first-1,by omega⟩
        let a := s.set (routineRow i 0) (s.word (routineRow j 0))
        let t := a.set (routineRow i 1) (a.word (routineRow j 1))
        apply finish t (rowSpan s j)
        · exact (input.set (sep_small (show live.val<9 by decide) i 0) _).set (sep_small (show live.val<9 by decide) i 1) _
        · simp [t,a,val,DirectoryFile.State.set,sep_small (show position.val<9 by decide)]
        · exact cursor
        · exact (fixed_routine _ _ _ _).trans (fixed_routine _ _ _ _)
        · simp [rowSpan,t,a,beginAt,lengthAt,val,DirectoryFile.State.set,routine_fields]
        · intro k diff; simp [rowSpan,t,a,beginAt,lengthAt,val,DirectoryFile.State.set,routine_fields,diff]
        · simp [spanStep_eq,show (s.word (routineRow i 1)).toNat=0 from nEq,i,firstZero,t,a,j]
        · simp [ReleaseDirectory.inheritBody,previous,firstZero,show first-1<255 by omega,j]
    · have pos : 0<(s.word (routineRow i 1)).toNat := by change 0<lengthAt s i; omega
      let a := s.set (routineRow i 0) (s.word position)
      have next : (a.word position).toNat + (a.word (routineRow i 1)).toNat = val s position+n := by
        simp [a,DirectoryFile.State.set,sep_small (show position.val<9 by decide),routine_fields,←nEq]
      have liveSize : (a.word live).toNat=w.length := by
        simpa [a,DirectoryFile.State.set,sep_small (show live.val<9 by decide)] using input.size.symm
      by_cases room : val s position+n≤w.length
      · let t := setNat a position (val s position+n)
        apply finish t ⟨val s position,n⟩
        · exact (input.set (sep_small (show live.val<9 by decide) i 0) _).set (by decide : live≠position) _
        · have limit : w.length<2^32 := input.size ▸ (s.word live).isLt
          simp [t,setNat,val,DirectoryFile.State.set,Nat.mod_eq_of_lt (by omega : val s position+n<2^32)]
        · exact room
        · exact (fixed_cursor _ _).trans (fixed_routine _ _ _ _)
        · simp [rowSpan,t,a,setNat,beginAt,lengthAt,val,DirectoryFile.State.set,routine_fields,
            Ne.symm (sep_small (show position.val<9 by decide) i 0),Ne.symm (sep_small (show position.val<9 by decide) i 1)]
          exact nEq
        · intro k diff
          simp [rowSpan,t,a,setNat,beginAt,lengthAt,val,DirectoryFile.State.set,routine_fields,diff,
            Ne.symm (sep_small (show position.val<9 by decide) k 0),Ne.symm (sep_small (show position.val<9 by decide) k 1)]
        · rw [spanStep_eq,if_pos pos]
          change advanceEffect i a=some t
          simp [advanceEffect,next,liveSize,room,t]
        · simp [ReleaseDirectory.inheritBody,zero]
      · rw [spanStep_eq,if_pos pos]
        change Option.Rel _ ((advanceEffect i a).bind _) _
        simp [advanceEffect,next,liveSize,room,guard,failure]

theorem span_prefix (w : ReleaseDirectory.Wire) (s : Registers cap) (input : Input s w)
    (cursor : val s position≤w.length) (sizes : List Nat) (len : sizes.length=val s routines) (fit : sizes.length≤min cap 255)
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
  exact span_table w sizes 0 s input cursor (by omega) (by simpa using encoded)

end RegScript.NanoBase.DirectoryMachine
