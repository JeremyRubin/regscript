import RegScript.Nano.Directory.SpanTable

namespace RegScript.NanoBase.DirectoryMachine
open DirectorySpans (Plan Span)

private theorem follow {a : Option α} {b : Option β} {P : α → β → Prop} {Q : γ → δ → Prop}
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
      (DirectoryPosition.read w p).bind (fun (n,x) =>
      (if n≤255 then DirectoryPosition.sizes w n x else none).bind (fun (ns,p) =>
      (DirectorySpans.split w.length p ns).bind (fun (rs,main) =>
        some (⟨h,bs,area,rs,main⟩,h.banks+n))))) := by
  unfold DirectoryPosition.after
  apply congrArg (DirectoryPosition.banks w h.banks 0 pos).bind
  funext p; obtain ⟨bs,a,x⟩ := p
  apply congrArg (DirectoryPosition.read w x).bind
  funext p; obtain ⟨n,y⟩ := p
  by_cases fit : n≤255 <;> simp [guard,fit,failure]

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

private theorem finish_value (s : Registers cap) (r : Row) (x : r≠charge) (y : r≠mainSize) :
    (finish s).word r=s.word r := by simp [finish,DirectoryFile.State.set,x,y]

private theorem stableSlot (s : Registers cap) (r : Row) (large : 9≤r.val) :
    (finish s).word r=s.word r := finish_value s r
  (fun eq => by rw [eq] at large; contradiction) (fun eq => by rw [eq] at large; contradiction)

private theorem finish_bank (s : Registers cap) (i : Fin 64) : descriptorAt (finish s) i=descriptorAt s i := by
  have stable (c : Fin 4) : (finish s).word (bankRow i c)=s.word (bankRow i c) :=
    stableSlot _ _ (show 9≤9+4*i.val+c.val from by omega)
  simp only [descriptorAt,val,stable]

private theorem bounds (s : Registers cap) (r : Row) (i : Fin 64) (lt9 : r.val<9) (v : Nat) :
    descriptorAt (setNat s r v) i=descriptorAt s i := by
  have off (c : Fin 4) : bankRow i c ≠ r := fun h => by
    have eq := congrArg Fin.val h; change 9+4*i.val+c.val=r.val at eq; omega
  simp [descriptorAt,setNat,val,DirectoryFile.State.set,off]

theorem rows_release (s : Registers cap) (w : ReleaseDirectory.Wire) (h : Compute.Header) (input : Input s w)
    (header : val s banks=h.banks) (bankLimit : h.banks≤64) (inside : val s position≤w.length) :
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
  intro b p _ _ bank
  obtain ⟨bs,used,at_⟩ := p
  obtain ⟨bIn,pc,arenaEq,bankEq,len,_,slots⟩ := bank
  rw [field_source _ bIn,pc]
  dsimp only
  cases field : DirectoryPosition.read w at_ with
  | none => exact .none
  | some p =>
    obtain ⟨n,pos⟩ := p
    obtain ⟨_,stop,n32⟩ := DirectoryPosition.read_limits _ _ _ _ field
    have small : w.length<2^32 := input.size ▸ (s.word live).isLt
    let c := setNat (setNat b routines n) position pos
    have cIn : Input c w := (bIn.set (by decide : live≠routines) _).set (by decide : live≠position) _
    have cPos : val c position=pos := by simp [c,setNat,val,DirectoryFile.State.set,Nat.mod_eq_of_lt (by omega : pos<2^32)]
    have cCount : val c routines=n := by
      simp [c,setNat,val,DirectoryFile.State.set,show routines≠position by decide,Nat.mod_eq_of_lt n32]
    have cBanks : c.word banks = b.word banks := rfl
    have cArena : c.word arena = b.word arena := rfl
    have cSlots (i : Fin 64) : descriptorAt c i=descriptorAt b i := (bounds _ position i (by decide) _).trans (bounds _ routines i (by decide) _)
    have sizes := size_prefix w c cIn (cPos ▸ stop)
    rw [cCount,cPos] at sizes
    simp only [Option.map_some,bind,Option.bind_some]
    apply follow sizes
    intro d pair ran readNS stored
    obtain ⟨ns,start⟩ := pair
    obtain ⟨dIn,dPos,dFixed,dLen,_,sizesAt⟩ := stored
    change ns.length=n at dLen
    have shape : n≤255 := by
      by_cases good : n≤255
      · exact good
      · simp [good] at readNS
    have refSizes : DirectoryPosition.sizes w n pos=some (ns,start) := by simpa only [shape,if_true] using readNS
    have fits : ns.length≤min cap 255 := by
      have occupied := DirectoryPosition.sizes_space _ _ _ _ _ refSizes
      have high := DirectoryPosition.sizes_bound _ _ _ _ _ refSizes stop
      have backing := input.fit
      have bytes := input.size
      omega
    have dCount : val d routines=n := (congrArg (fun p : Fixed => p.routines.toNat) dFixed).trans cCount
    have checked := span_prefix w d dIn (dPos ▸ DirectoryPosition.sizes_bound _ _ _ _ _ refSizes stop) ns (dCount ▸ dLen) fits (by
      intro i prior; simpa only [Nat.sub_zero] using sizesAt i (Nat.zero_le _) (by change i.val<0+n; omega))
    rw [dPos] at checked
    apply follow checked
    intro f pair _ splitOK final
    obtain ⟨rs,main⟩ := pair
    obtain ⟨fIn,fPos,fSize,fFixed,rLen,_,rSlots⟩ := final
    have params := fFixed.trans dFixed
    have getBanks : val f banks=h.banks := (congrArg (fun p : Fixed => p.banks.toNat) params).trans
      (congrArg BitVec.toNat (cBanks.trans (bankEq.trans aBanks)) |>.trans header)
    have getRoutines : val f routines=n := (congrArg (fun p : Fixed => p.routines.toNat) params).trans cCount
    have getArena : val f arena=used := (congrArg (fun p : Fixed => p.arena.toNat) params).trans
      ((congrArg BitVec.toNat cArena).trans arenaEq)
    have getSlot (i : Fin 64) : descriptorAt f i=descriptorAt b i := (congrArg (fun p : Fixed => p.slots i) params).trans (cSlots i)
    have endFits := split_end _ _ _ _ _ none splitOK (DirectoryPosition.sizes_bound _ _ _ _ _ refSizes stop)
    have usedFits : (f.word position).toNat≤(f.word live).toNat := by
      change val f position≤val f live; rw [fPos,←fIn.size]; exact endFits
    have diff : val (finish f) mainSize = w.length-val f position := by
      change (f.word live-f.word position).toNat=_
      rw [BitVec.toNat_sub_of_le usedFits,fIn.size]
    have add : val (finish f) charge=h.banks+n := by
      change (f.word banks+f.word routines).toNat=_
      rw [BitVec.toNat_add]
      change (val f banks+val f routines)%2^32=_
      rw [getBanks,getRoutines,Nat.mod_eq_of_lt (by omega)]
    change bs.length=h.banks at len
    change ns.length=n at dLen
    change rs.length=ns.length at rLen
    refine .some ⟨(fIn.set (by decide : live≠mainSize) _).set (by decide : live≠charge) _,rfl,len.trans getBanks.symm,?_,getArena.symm,(rLen.trans dLen).trans getRoutines.symm,?_,fPos.symm,fSize.trans diff.symm,add.symm⟩
    · intro i within
      have row := slots i (Nat.zero_le _) (show i.val<0+h.banks from by change i.val<bs.length at within; omega)
      change bs[i.val]?=some (descriptorAt (finish f) i)
      rw [finish_bank,getSlot]
      simpa only [Nat.sub_zero] using row
    · intro i within
      have row := rSlots i (Nat.zero_le _) (show i.val<0+ns.length from by change i.val<rs.length at within; omega)
      have keep (k : Fin 2) : (finish f).word (routineRow i k)=f.word (routineRow i k) :=
        stableSlot _ _ (Nat.le_trans (by decide : 9≤265) (routine_low i k))
      simpa only [Nat.sub_zero,rowSpan,beginAt,lengthAt,val,keep] using row

/-- The authenticated byte buffer and header feed one scalar body. The
source relation agrees on all failure cases and all emitted directory
values without assuming initial contents of any scratch or output row. -/
theorem body_release (f : Frame (size cap)) (h : Compute.Header)
    (fit : val (state cap f) live≤cap) (header : val (state cap f) banks=h.banks)
    (bankLimit : h.banks≤64) (inside : val (state cap f) position≤(wire (state cap f)).length) :
    Option.Rel (fun out plan => Reports (wire (state cap f)) h (state cap out) plan) (run (body cap) f)
      (DirectoryPosition.after (wire (state cap f)) h (val (state cap f) position)) := by
  have gates := body_eq cap f fit
  rw [directoryOp_eq] at gates
  have source := rows_release (state cap f) _ h ⟨fit,rfl⟩ header bankLimit inside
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
