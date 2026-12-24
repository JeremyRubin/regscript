import RegScript.Nano.Raw.Spend
import RegScript.Nano.Fresh.State
import RegScript.Nano.Directory.Refinement
import RegScript.Nano.Presented.Header

namespace RegScript.NanoBase.PresentedExecution
open CandidateProbe OperandFrame DirectoryMachine

set_option maxRecDepth 4096
attribute [local irreducible] PresentedAdmission.size DirectoryMachine.size PresentedDirectory.capacity
  CandidateFrame.size StoreFrame.store

private def Fits (b : ReleaseDirectory.Bank) := 0<b.capacity ∧ b.capacity≤RawSpend.cells ∧ b.width≤520

private theorem rowValue (s : PresentedFrame.Shape) (f : Frame (PresentedScan.size s)) (r : Row) :
    (PinnedWord.value ((PresentedScan.program s).inside (words (PresentedDirectory.capacity s) r)).pin f).toNat =
      val (state (PresentedDirectory.capacity s) ((PresentedScan.program s).get f)) r := rfl

private theorem fields (s : Registers cap) (i : Fin 64) (b : ReleaseDirectory.Bank) (same : descriptorAt s i=b) :
    val s (bankRow i 1)=b.capacity ∧ val s (bankRow i 2)=b.widthWord ∧ val s (bankRow i 3)=b.stride := by
  cases same; exact ⟨rfl,rfl,rfl⟩

private theorem descriptorValues (s : PresentedFrame.Shape) (f : Frame (PresentedScan.size s))
    (i : Fin 64) (b : ReleaseDirectory.Bank)
    (same : descriptorAt (state (PresentedDirectory.capacity s) ((PresentedScan.program s).get f)) i=b) :
    (PinnedWord.value ((descriptors s).capacity i) f).toNat=b.capacity ∧
      (PinnedWord.value ((descriptors s).width i) f).toNat=b.widthWord ∧
      (PinnedWord.value ((descriptors s).stride i) f).toNat=b.stride := by
  obtain ⟨capacity,width,stride⟩ := fields _ _ _ same
  exact ⟨(rowValue s f (bankRow i 1)).trans capacity,(rowValue s f (bankRow i 2)).trans width,
    (rowValue s f (bankRow i 3)).trans stride⟩

private theorem allocated (wire : ReleaseDirectory.Wire) (count used pc : Nat)
    (bs : List ReleaseDirectory.Bank) (endPos next : Nat)
    (ok : DirectoryPosition.banks wire count used pc=some (bs,endPos,next)) :
    bs.length=count ∧ ∀ b∈bs, Fits b := by
  induction count generalizing used pc bs endPos next with
  | zero => cases ok; simp
  | succ k ih =>
    simp only [DirectoryPosition.banks,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨c,pos⟩,_,⟨amount,pos'⟩,_,b,installed,⟨rest,last_,cursor⟩,tail,eq⟩ := ok
    cases eq
    obtain ⟨n,room⟩ := ih _ _ _ _ _ tail
    obtain ⟨_,cap,width,_,_⟩ := DirectoryMachine.place_facts _ _ _ _ installed
    have positive : 0<b.capacity := (ReleaseDirectory.place_ok installed).2.2.1.2.2.1
    exact ⟨by simp [n], List.forall_mem_cons.mpr
      ⟨⟨positive,cap ▸ RawSpend.capacity_bound _ _ _ _ installed,width⟩,room⟩⟩

private theorem bankBounds (wire : ReleaseDirectory.Wire) (plan : DirectorySpans.Plan) (charge : Nat)
    (ok : DirectoryPosition.parse wire=some (plan,charge)) :
    plan.banks.length≤64 ∧ ∀ b∈plan.banks, Fits b := by
  simp only [DirectoryPosition.parse,DirectoryPosition.after,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨hdr,rest⟩,header,⟨bs,used,pos⟩,table,_,_,⟨_,_⟩,_,⟨_,_⟩,_,eq⟩ := ok
  cases eq
  obtain ⟨count,room⟩ := allocated _ _ _ _ _ _ _ table
  exact ⟨count ▸ (PresentedFrame.header_bounds _ _ _ header).1,room⟩

/-- All initially allocated banks have representable shapes and values. The paid transaction enters with empty registers as well. -/
theorem fresh_fits (wire : ReleaseDirectory.Wire) (plan : DirectorySpans.Plan) (charge : Nat)
    (parsed : DirectoryPosition.parse wire=some (plan,charge)) (stream : Bytes) (remaining : Nat) :
    StoreFrame.fits 64 RawSpend.cells
      ({banks:=ReleaseInterpreter.initialBanks plan.banks,stream,remaining} : ReleaseMachine.State) := by
  obtain ⟨bound,shape⟩ := bankBounds wire plan charge parsed
  by_cases empty : plan.banks=[]
  · rw [empty]
    change StoreFrame.fits 64 RawSpend.cells {banks:=ReleaseInterpreter.initialBanks []} = true
    decide
  have init : ReleaseInterpreter.initialBanks plan.banks=plan.banks.map ReleaseInterpreter.freshBank := by
    cases eq : plan.banks with
    | nil => contradiction
    | cons => rfl
  rw [init]
  simp only [StoreFrame.fits,List.length_map,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const]
  refine ⟨⟨bound,by decide⟩,?_⟩
  intro b has
  obtain ⟨d,declared,rfl⟩ := List.mem_map.mp has
  obtain ⟨positive,cap,width⟩ := shape d declared
  have limit : d.capacity<2^64 := Nat.lt_of_le_of_lt cap (by decide)
  simp only [StoreFrame.validBank,ReleaseInterpreter.freshBank,Bool.and_eq_true,decide_eq_true_eq,
    ReleaseDirectory.Bank.initialValues,List.length_replicate,List.all_eq_true]
  refine ⟨⟨by unfold ReleaseDirectory.Bank.count;split <;> omega,positive,cap,limit,width⟩,?_⟩
  intro x mem
  rw [(List.mem_replicate.mp mem).2,ReleaseDirectory.Bank.zeroValue]
  split <;> simp_all

private theorem storeState (p : FreshBank.Ports n) (source : Frame n) (st : Frame (StoreFrame.size 64 RawSpend.cells))
    (bs : List ReleaseDirectory.Bank) (stream : Bytes) (remaining : Nat) (bound : bs.length≤64)
    (well : ∀ b∈bs, Fits b) (count : (PinnedWord.value p.count source).toNat=bs.length)
    (rows : ∀ i b, bs[i.val]?=some b →
      (PinnedWord.value (p.capacity i) source).toNat=b.capacity ∧
      (PinnedWord.value (p.width i) source).toNat=b.widthWord ∧ (PinnedWord.value (p.stride i) source).toNat=b.stride)
    (configs : ∀ i, bits ((StoreFrame.bankConfig i RawSpend.cells).get st)=FreshBank.expected p i source)
    (regs : ∀ i, ((StoreFrame.store 64 RawSpend.cells).register i).get st=BankProgram.encodeValue 520 [])
    (slots : ∀ id j, ∃ old : Frame Width, old OperandFrame.live=false ∧
      (((StoreFrame.store 64 RawSpend.cells).bank id).slots j).get st=FreshBank.initializedRow
        ((StoreFrame.bankConfig id RawSpend.cells).get st) j old) :
    StoreHolds (StoreFrame.store 64 RawSpend.cells) st {banks:=ReleaseInterpreter.initialBanks bs,stream,remaining} := by
  have fit (i : Fin 64) (active : i.val<FreshBank.active p source) :
      0<(FreshBank.capacity p source i).toNat ∧ (FreshBank.capacity p source i).toNat≤RawSpend.cells ∧
      (FreshBank.described p source i).width≤520 := by
    change 0<_ ∧ _≤RawSpend.cells ∧ (FreshBank.width p source i).toNat%1024≤520
    rw [FreshBank.active,count] at active
    by_cases empty : bs.length=0
    · simp only [FreshBank.capacity,FreshBank.width,count,empty,if_true]
      decide
    have inside : i.val<bs.length := by omega
    obtain ⟨c,w,_⟩ := rows i bs[i.val] (List.getElem?_eq_getElem inside)
    simp only [FreshBank.capacity,FreshBank.width,count,empty,if_false,c,w]
    exact well _ (List.getElem_mem _)
  have holds := FreshBank.represents p source RawSpend.cells st stream remaining configs regs slots fit
  have same := FreshBank.banks_eq p source bs bound count (by
    intro i b h
    have inside := (List.getElem?_eq_some_iff.mp h).choose
    have pos : bs.length≠0 := by omega
    simp only [FreshBank.capacity,FreshBank.width,FreshBank.stride,count,pos,if_false]
    exact rows i b h)
  exact congrArg (fun b => StoreHolds (StoreFrame.store 64 RawSpend.cells) st
    {banks:=b,stream,remaining}) same |>.mp holds

/-- Install the checked directory. Initially unoccupied rows may carry
arbitrary payload bits; every live array row receives its declared zero. -/
theorem installed (s : PresentedFrame.Shape) (extra : Nat) (f : Frame (Machine s RawSpend.cells extra))
    (wire : ReleaseDirectory.Wire) (plan : DirectorySpans.Plan) (charge : Nat)
    (ok : DirectoryPosition.parse wire=some (plan,charge)) (stream : Bytes) (remaining : Nat)
    (reported : Reports wire plan.header (state (PresentedDirectory.capacity s)
      ((PresentedWalk.directory s 64 RawSpend.cells (workspace extra)).get f)) (plan,charge))
    (empty : ∀ id j, let cell := ((StoreFrame.store 64 RawSpend.cells).bank id).slots j
      (PresentedWalk.store s 64 RawSpend.cells (workspace extra)).get f (cell.pin OperandFrame.live)=false) :
    ∃ g, run (fresh s RawSpend.cells extra) f=some g ∧
      (PresentedWalk.scanned s 64 RawSpend.cells (workspace extra)).get g =
        (PresentedWalk.scanned s 64 RawSpend.cells (workspace extra)).get f ∧
      StoreHolds (StoreFrame.store 64 RawSpend.cells)
        ((PresentedWalk.store s 64 RawSpend.cells (workspace extra)).get g)
        {banks:=ReleaseInterpreter.initialBanks plan.banks,stream,remaining} := by
  let cs := RawSpend.cells
  let sc := PresentedWalk.scanned s 64 cs (workspace extra)
  let st := PresentedWalk.store s 64 cs (workspace extra)
  let p := descriptors s
  have dir := Layout.inside_get sc (PresentedScan.program s) f
  change (PresentedWalk.directory s 64 cs (workspace extra)).get f = (PresentedScan.program s).get (sc.get f) at dir
  rw [dir] at reported
  obtain ⟨bound,well⟩ := bankBounds wire plan charge ok
  have count : (PinnedWord.value p.count (sc.get f)).toNat=plan.banks.length := reported.banks.symm
  have descriptor (i : Fin 64) (b : ReleaseDirectory.Bank) (h : plan.banks[i.val]?=some b) :
      (PinnedWord.value (p.capacity i) (sc.get f)).toNat=b.capacity ∧
      (PinnedWord.value (p.width i) (sc.get f)).toNat=b.widthWord ∧
      (PinnedWord.value (p.stride i) (sc.get f)).toNat=b.stride := by
    have inside := (List.getElem?_eq_some_iff.mp h).choose
    have actual := Option.some.inj ((reported.descriptors i inside).symm.trans h)
    exact descriptorValues s (sc.get f) i b actual
  obtain ⟨g,ran,read,configs,regs,slots⟩ := fresh_eq s cs extra f
  exact ⟨g,ran,read,storeState p (sc.get f) (st.get g) plan.banks stream remaining bound well count descriptor configs regs
    (fun id j => ⟨_,empty id j,slots id j⟩)⟩

end RegScript.NanoBase.PresentedExecution
