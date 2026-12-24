import RegScript.Nano.Directory.SpanTable

namespace RegScript.NanoBase.DirectoryMachine
open DirectorySpans (Plan Span)

private theorem split_end (n pos : Nat) (sizes : List Nat) (rs : List Span) (main : Span)
    (prev : Option Span) (source : DirectorySpans.split n pos sizes prev=some (rs,main)) (ok : pos≤n) : main.start≤n := by
  induction sizes generalizing pos rs main prev with
  | nil => cases source; exact ok
  | cons k tail ih =>
    by_cases room : pos+k≤n
    · simp only [DirectorySpans.split,guard,room,if_true,bind,Option.bind_eq_some_iff] at source
      obtain ⟨_,_,_,_,⟨_,_⟩,rest,last⟩ := source
      cases last
      exact ih _ _ _ _ rest room
    · simp [DirectorySpans.split,guard,room,failure] at source

private theorem after_rows (w : ReleaseDirectory.Wire) (h : Compute.Header) (pos : Nat) :
    DirectoryPosition.after w h pos =
      (DirectoryPosition.banks w h.banks 0 pos).bind (fun (bs,area,p) =>
      (guard ((bs.map ReleaseDirectory.Bank.cursorCount).sum≤255) : Option Unit).bind (fun _ =>
      (DirectoryPosition.sizes w h.routines p).bind (fun (ns,p) =>
      (DirectorySpans.split w.length p (ns.map ReleaseDirectory.Descriptor.size)).bind (fun (rs,main) =>
        some (⟨h,bs,area,rs,main,ns⟩,h.banks+h.routines))))) := by rfl

/-- Every public directory register and active table row, in declaration
order. Undeclared rows are private scratch and may hold arbitrary bits. -/
structure Reports (w : ReleaseDirectory.Wire) (h : Compute.Header) (s : Registers cap) (res : Plan × Nat) : Prop where
  input : Input s w
  header : res.1.header=h
  banks : res.1.banks.length=val s DirectoryMachine.banks
  descriptors : ∀ i : Fin 64, i.val<res.1.banks.length → res.1.banks[i.val]?=some (descriptorAt s i)
  arena : res.1.bankBytes=val s DirectoryMachine.arena
  routines : res.1.routines.length=val s DirectoryMachine.routines
  spans : ∀ i : Fin 255, i.val<res.1.routines.length → res.1.routines[i.val]?=some ⟨beginAt s i,lengthAt s i⟩
  start : res.1.main.start=val s position
  extent : res.1.main.size=val s mainSize
  cost : res.2=val s charge
  arities : ∀ i : Fin 255, i.val<res.1.descriptors.length →
    (res.1.descriptors.map ReleaseDirectory.Descriptor.arity)[i.val]?=some (val s (arityRow i))
  returns : ∀ i : Fin 255, i.val<res.1.descriptors.length →
    (res.1.descriptors.map ReleaseDirectory.Descriptor.returns)[i.val]?=some (val s (returnsRow i))

private theorem finish_value (s : Registers cap) (r : Row) (x : r≠charge) (y : r≠mainSize) :
    (finish s).word r=s.word r := by simp [finish,DirectoryFile.State.set,x,y]

private theorem stableSlot (s : Registers cap) (r : Row) (large : 9≤r.val) :
    (finish s).word r=s.word r := finish_value s r
  (fun eq => by rw [eq] at large; contradiction) (fun eq => by rw [eq] at large; contradiction)

private theorem finish_bank (s : Registers cap) (i : Fin 64) : descriptorAt (finish s) i=descriptorAt s i := by
  have stable (c : Fin 5) : (finish s).word (bankRow i c)=s.word (bankRow i c) :=
    stableSlot _ _ (show 9≤9+5*i.val+c.val from by omega)
  simp only [descriptorAt,val,stable]

theorem rows_release (s : Registers cap) (w : ReleaseDirectory.Wire) (h : Compute.Header) (input : Input s w)
    (header : val s banks=h.banks) (count : val s routines=h.routines) (shape : h.routines≤255)
    (bankLimit : h.banks≤64) (inside : val s position≤w.length) :
    Option.Rel (Reports w h) (parseRows s) (DirectoryPosition.after w h (val s position)) := by
  let a := s.set arena 0
  have aInput : Input a w := input.set (by decide : live≠arena) _
  have aBanks : a.word banks=s.word banks := rfl
  have aCount : val a banks=h.banks := header
  have aPos : val a position=val s position := rfl
  have table := bank_prefix w a aInput (aCount ▸ bankLimit) (aPos ▸ inside)
  rw [aCount,aPos,show val a arena=0 from rfl] at table
  rw [parseRows,after_rows]
  apply follow table
  intro b p _ parsed bank
  obtain ⟨bs,used,at_⟩ := p
  obtain ⟨bIn,pc,arenaEq,bankEq,rc,len,_,slots⟩ := bank
  have bc : (b.word banks).toNat=h.banks := (congrArg BitVec.toNat bankEq).trans aCount
  change bs.length=h.banks at len
  have active : listed b=bs := by
    apply List.ext_getElem
    · simp [listed,bc,len,bankLimit]
    intro j _ inside
    let i : Fin 64 := ⟨j,by omega⟩
    have row := slots i (Nat.zero_le _) (by change j<0+h.banks;omega)
    change bs[j-0]?=some (descriptorAt b i) at row
    rw [Nat.sub_zero,List.getElem?_eq_getElem inside] at row
    rw [Option.some.inj row]
    simp [listed,i,descriptorAt,val]
  have checkedBanks : (b.word banks).toNat≤64 := by omega
  by_cases cursorLimit : (bs.map ReleaseDirectory.Bank.cursorCount).sum≤255
  case neg =>
    simp only [checkCursors,checkedBanks,active,cursorLimit,and_false,if_false,guard,failure,Option.bind_none]
    exact .none
  simp only [checkCursors,checkedBanks,active,cursorLimit,and_self,if_true,guard,pure,Option.bind_some]
  have stop := DirectoryPosition.banks_bound _ _ _ _ _ _ _ parsed inside
  have cCount : val b routines=h.routines := (congrArg BitVec.toNat rc).trans count
  have sizes := size_prefix w b bIn (pc ▸ stop)
  rw [cCount,pc,if_pos shape] at sizes
  apply follow sizes
  intro d pair ran refSizes stored
  obtain ⟨ns,start⟩ := pair
  obtain ⟨dIn,dPos,dFixed,dLen,_,sizesAt⟩ := stored
  change ns.length=h.routines at dLen
  have fits : ns.length≤min cap 255 := by
    have occupied := DirectoryPosition.sizes_space _ _ _ _ _ refSizes
    have high := DirectoryPosition.sizes_bound _ _ _ _ _ refSizes stop
    have backing := input.fit
    have bytes := input.size
    omega
  have dCount : val d routines=h.routines := (congrArg (fun p : Fixed => p.routines.toNat) dFixed).trans cCount
  have recorded (i : Fin 255) (hi : i.val<ns.length) : ns[i.val]?=some (routineAt d i) := by
    simpa only [Nat.sub_zero] using sizesAt i (Nat.zero_le _) (by change i.val<0+h.routines; omega)
  have checked := span_prefix w d dIn (dPos ▸ DirectoryPosition.sizes_bound _ _ _ _ _ refSizes stop)
    (ns.map ReleaseDirectory.Descriptor.size) (by simp [dCount,dLen]) (by simpa using fits) (by
    intro i prior
    rw [List.length_map] at prior
    rw [List.getElem?_map,recorded i prior]
    rfl)
  rw [dPos] at checked
  apply follow checked
  intro f pair _ splitOK final
  obtain ⟨rs,main⟩ := pair
  obtain ⟨fIn,fPos,fSize,fFixed,masks,rLen,_,rSlots⟩ := final
  have params := fFixed.trans dFixed
  have getBanks : val f banks=h.banks := (congrArg (fun p : Fixed => p.banks.toNat) params).trans
    (congrArg BitVec.toNat (bankEq.trans aBanks) |>.trans header)
  have getRoutines : val f routines=h.routines := (congrArg (fun p : Fixed => p.routines.toNat) params).trans cCount
  have getArena : val f arena=used := (congrArg (fun p : Fixed => p.arena.toNat) params).trans
    arenaEq
  have getSlot (i : Fin 64) : descriptorAt f i=descriptorAt b i := congrArg (fun p : Fixed => p.slots i) params
  have endFits := split_end _ _ _ _ _ none splitOK (DirectoryPosition.sizes_bound _ _ _ _ _ refSizes stop)
  have usedFits : (f.word position).toNat≤(f.word live).toNat := by
    change val f position≤val f live; rw [fPos,←fIn.size]; exact endFits
  have diff : val (finish f) mainSize = w.length-val f position := by
    change (f.word live-f.word position).toNat=_
    rw [BitVec.toNat_sub_of_le usedFits,fIn.size]
  have add : val (finish f) charge=h.banks+h.routines := by
    change (f.word banks+f.word routines).toNat=_
    rw [BitVec.toNat_add]
    change (val f banks+val f routines)%2^32=_
    rw [getBanks,getRoutines,Nat.mod_eq_of_lt (by omega)]
  change rs.length=(ns.map ReleaseDirectory.Descriptor.size).length at rLen
  rw [List.length_map] at rLen
  have keepMeta (i : Fin 255) : metadata (finish f) i=metadata d i := by
    rw [←masks i]
    simp only [metadata,val,stableSlot f (arityRow i) (show 9≤839+i.val from by omega),
      stableSlot f (returnsRow i) (show 9≤1094+i.val from by omega)]
  refine .some ⟨(fIn.set (by decide : live≠mainSize) _).set (by decide : live≠charge) _,rfl,len.trans getBanks.symm,?_,getArena.symm,(rLen.trans dLen).trans getRoutines.symm,?_,fPos.symm,fSize.trans diff.symm,add.symm,?_,?_⟩
  · intro i within
    have row := slots i (Nat.zero_le _) (show i.val<0+h.banks from by change i.val<bs.length at within; omega)
    change bs[i.val]?=some (descriptorAt (finish f) i)
    rw [finish_bank,getSlot]
    simpa only [Nat.sub_zero] using row
  · intro i within
    have row := rSlots i (Nat.zero_le _) (show i.val<0+(ns.map ReleaseDirectory.Descriptor.size).length from by change i.val<rs.length at within; rw [List.length_map];omega)
    have keep (k : Fin 2) : (finish f).word (routineRow i k)=f.word (routineRow i k) :=
      stableSlot _ _ (Nat.le_trans (by decide : 9≤329) (routine_low i k))
    simpa only [Nat.sub_zero,rowSpan,beginAt,lengthAt,val,keep] using row
  · intro i within
    change (ns.map ReleaseDirectory.Descriptor.arity)[i.val]?=_
    rw [List.getElem?_map,recorded i within]
    exact congrArg (fun q => some q.1) (keepMeta i).symm
  · intro i within
    change (ns.map ReleaseDirectory.Descriptor.returns)[i.val]?=_
    rw [List.getElem?_map,recorded i within]
    exact congrArg (fun q => some q.2) (keepMeta i).symm

/-- The authenticated byte buffer and header feed one scalar body. The
source relation agrees on all failure cases and all emitted directory
values without assuming initial contents of any scratch or output row. -/
theorem body_release (f : Frame (size cap)) (h : Compute.Header)
    (fit : val (state cap f) live≤cap) (header : val (state cap f) banks=h.banks)
    (count : val (state cap f) routines=h.routines) (shape : h.routines≤255)
    (bankLimit : h.banks≤64) (inside : val (state cap f) position≤(wire (state cap f)).length) :
    Option.Rel (fun out plan => Reports (wire (state cap f)) h (state cap out) plan) (run (body cap) f)
      (DirectoryPosition.after (wire (state cap f)) h (val (state cap f) position)) := by
  have gates := body_eq cap f fit
  rw [directoryOp_eq] at gates
  have source := rows_release (state cap f) _ h ⟨fit,rfl⟩ header count shape bankLimit inside
  cases x : run (body cap) f <;> cases y : parseRows (state cap f) <;> rw [x,y] at gates
  · rw [y] at source
    cases z : DirectoryPosition.after _ _ _ with
    | none => exact .none
    | some p => rw [z] at source; cases source
  · cases gates
  · cases gates
  · obtain ⟨_,same⟩ := Option.rel_some_some.mp gates
    rw [y] at source
    cases z : DirectoryPosition.after _ _ _ with
    | none => rw [z] at source; cases source
    | some p => rw [z] at source; exact .some (same ▸ Option.rel_some_some.mp source)

end RegScript.NanoBase.DirectoryMachine
