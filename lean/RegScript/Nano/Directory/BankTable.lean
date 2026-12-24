import RegScript.Nano.Directory.Entry

namespace RegScript.NanoBase.DirectoryMachine

theorem andThen {a : Option α} {b : Option β} {P : α → β → Prop} {Q : γ → δ → Prop}
    (agree : Option.Rel P a b) (f : α → Option γ) (g : β → Option δ)
    (next : ∀ x y, P x y → Option.Rel Q (f x) (g y)) :
    Option.Rel Q (a.bind f) (b.bind g) := by
  cases agree with
  | none => exact .none
  | some h => exact next _ _ h

theorem correspondence {a : Option α} {b : Option β} {P : α → β → Prop} {Q : α → γ → Prop}
    (agree : Option.Rel P a b) (g : β → γ) (next : ∀ x y, P x y → Q x (g y)) :
    Option.Rel Q a (b.map g) := by
  cases agree with
  | none => exact .none
  | some h => exact .some (next _ _ h)

def bankIndex (i : Nat) (s : Registers cap) := if ok : i<64 then bankStep ⟨i,ok⟩ s else none

private theorem keeps (i : Nat) (s t : Registers cap) (ok : bankIndex i s = some t) : t.word banks=s.word banks := by
  unfold bankIndex at ok
  split at ok
  · rename_i h
    simp only [bankStep,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨s1,a,s2,b,loc⟩ := ok
    obtain ⟨row,_,rfl⟩ := Option.map_eq_some_iff.mp loc
    exact (putBank_keeps _ _ _ _ banks (by decide) (by decide)).trans
      ((field_preserves _ _ _ _ b (by decide) (by decide)).trans (field_preserves _ _ _ _ a (by decide) (by decide)))
  · contradiction

structure BankTable (w : ReleaseDirectory.Wire) (s : Registers cap) (first k : Nat) (t : Registers cap)
    (res : List ReleaseDirectory.Bank × Nat × Nat) : Prop where
  backing : Input t w
  cursor : val t position=res.2.2
  used : val t arena=res.2.1
  count : t.word banks=s.word banks
  routineCount : t.word routines=s.word routines
  length : res.1.length=k
  before : ∀ i : Fin 64, i.val<first → descriptorAt t i=descriptorAt s i
  rows : ∀ i : Fin 64, first≤i.val → i.val<first+k → res.1[i.val-first]?=some (descriptorAt t i)

private theorem source_cons (w : ReleaseDirectory.Wire) (k used pos : Nat) :
    DirectoryPosition.banks w (k+1) used pos = (oneBank w used pos).bind (fun (b,u,p) =>
      (DirectoryPosition.banks w k u p).map fun (bs,e,q) => (b::bs,e,q)) := by
  simp only [DirectoryPosition.banks,oneBank,bind,Option.bind_assoc,Option.bind_some,pure]
  apply congrArg (DirectoryPosition.read w pos).bind
  funext pair; obtain ⟨c,p⟩ := pair
  apply congrArg (DirectoryPosition.read w p).bind
  funext pair; obtain ⟨n,q⟩ := pair
  apply congrArg (ReleaseDirectory.place used c n).bind
  funext b
  cases h : DirectoryPosition.banks w k (used+n*b.stride) q with
  | none => rfl
  | some triple => obtain ⟨_,_,_⟩ := triple; rfl

theorem bank_table (w : ReleaseDirectory.Wire) (k first : Nat) (s : Registers cap) (input : Input s w)
    (fits : first+k≤64) :
    Option.Rel (BankTable w s first k)
      ((List.range' first k).foldlM (fun t n => bankIndex n t) s)
      (DirectoryPosition.banks w k (val s arena) (val s position)) := by
  induction k generalizing first s with
  | zero =>
    exact .some ⟨input,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ lo hi => by omega⟩
  | succ k ih =>
    rw [List.range'_succ,List.foldlM_cons,source_cons]
    have index : first<64 := by omega
    have first_ := bank_source s w ⟨first,index⟩ input
    apply andThen (P := BankChange w s ⟨first,index⟩) (by simpa only [bankIndex,dif_pos index] using first_) _ _
    intro t tuple step
    obtain ⟨b,used,pos⟩ := tuple
    obtain ⟨mem,pc,arena_,count,rc,slot,others⟩ := step
    have tail := ih (first+1) t mem (by omega)
    rw [pc,arena_] at tail
    apply correspondence tail
    intro u rest agree
    obtain ⟨bs,last,endPos⟩ := rest
    obtain ⟨back,pc2,area2,count2,rc2,len,before,stored⟩ := agree
    refine ⟨back,pc2,area2,count2.trans count,rc2.trans rc,congrArg Nat.succ len,?_,?_⟩
    · intro j old
      exact (before j (by omega)).trans (others j (by intro eq; have h : j.val=first := congrArg Fin.val eq; omega))
    · intro j lo hi
      by_cases eq : j.val=first
      · have same : j=(⟨first,index⟩ : Fin 64) := Fin.ext eq
        subst j
        have at_ := before ⟨first,index⟩ (by simp)
        simpa only [Nat.sub_self,List.getElem?_cons_zero] using congrArg some (at_.trans slot).symm
      · have offset : j.val-first=(j.val-(first+1))+1 := by omega
        rw [offset,List.getElem?_cons_succ]
        exact stored j (by omega) (by omega)

theorem bank_prefix (w : ReleaseDirectory.Wire) (s : Registers cap) (input : Input s w)
    (header : val s banks≤64) (start : val s position≤w.length) :
    let bound := min (cap/2) 64
    Option.Rel (BankTable w s 0 (val s banks))
      (counted banks bound (fun i => bankStep (i.castLE (Nat.min_le_right ..))) s)
      (DirectoryPosition.banks w (val s banks) (val s arena) (val s position)) := by
  let bound := min (cap/2) 64
  have entry (i : Fin bound) : bankStep (i.castLE (Nat.min_le_right ..)) = bankIndex (cap:=cap) i.val := by
    have small := i.isLt
    have size : i.val<64 := Nat.lt_of_lt_of_le small (Nat.min_le_right ..)
    funext st
    simp only [bankIndex,dif_pos size]; rfl
  dsimp only
  rw [show (fun i : Fin bound => bankStep (cap:=cap) (i.castLE (Nat.min_le_right ..))) =
    (fun i => bankIndex i.val) from funext entry,counted_prefix _ _ _ _ keeps]
  by_cases over : bound<val s banks
  · rw [if_pos over]
    cases outcome : DirectoryPosition.banks w (val s banks) (val s arena) (val s position) with
    | none => exact .none
    | some p =>
      obtain ⟨bs,used,cursor⟩ := p
      have minBytes := DirectoryPosition.banks_space _ _ _ _ _ _ _ outcome
      have live_ := DirectoryPosition.banks_limit _ _ _ _ _ _ _ outcome start
      have backing := input.size
      have capped := input.fit
      dsimp [bound] at over
      omega
  · rw [if_neg over]
    exact bank_table w _ 0 s input (by omega)

end RegScript.NanoBase.DirectoryMachine
