import RegScript.NanoFreshTable

namespace RegScript.NanoBase.FreshBank
open CandidateProbe OperandFrame ReleaseMachine

attribute [local irreducible] count StoreFrame.store StoreFrame.bankConfig

/-- Only the directory and the bounded number of possible bank rows
determine this code. The declaration values remain on input pins. -/
def table (cs : Nat) (src : Layout n m) (machine : Layout (StoreFrame.size 64 cs) m) (scratch : Layout count m)
    (apart : before src scratch) (storeFree : before scratch machine) (inputsFree : before src machine) : Table n m where
  source := src
  scratch := scratch
  entry i := embedding machine (StoreFrame.bankConfig i cs)
  away := apart
  off _ := outside_embedding machine _ scratch storeFree
  sourceFree _ := outside_embedding machine _ src inputsFree
  distinct i j h := embedding_before machine _ _ (StoreFrame.configs_before i j cs h)

private def registers (reg : Fin 15 → Layout w m) (v : Frame w) : List (Fin 15) → Body m
  | [] => .skip
  | i::is => .seq ((reg i).link (Product.constant v)) (registers reg v is)

private theorem reset_registers (reg : Fin 15 → Layout w m) (v : Frame w) (is : List (Fin 15)) (f : Frame m)
    (different : ∀ i j, i≠j → before (reg i) (reg j)) :
    ∃ g, run (registers reg v is) f = some g ∧
      (∀ i, (reg i).get g = if i∈is then v else (reg i).get f) ∧
      ∀ j, (∀ i∈is, (reg i).localPin j=none) → g j=f j := by
  induction is generalizing f with
  | nil => exact ⟨f,rfl,by simp,by simp⟩
  | cons i is ih =>
    let h := (reg i).put f v
    obtain ⟨g,ran,rows,rest⟩ := ih h
    refine ⟨g,?_,?_,?_⟩
    · rw [registers,run,Layout.link_eq,Product.constant_eq]; exact ran
    · intro k
      rw [rows]
      by_cases seen : k∈is
      · simp [seen]
      · by_cases same : k=i
        · subst k
          simp only [seen,if_false,List.mem_cons_self,if_true]
          exact Layout.get_put ..
        · have old : (reg k).get h = (reg k).get f := by
            funext j
            change ((reg i).put f v) ((reg k).pin j)=f ((reg k).pin j)
            rw [Layout.put,different k i same j]
          simp only [seen,if_false,List.mem_cons,same,or_self]
          exact old
    · intro j off
      exact (rest j (fun k mem => off k (List.mem_cons_of_mem _ mem))).trans
        (show h j=f j by simp [h,Layout.put,off i (List.mem_cons_self ..)])

def start (p : Ports n) (cs : Nat) (src : Layout n m) (store : Layout (StoreFrame.size 64 cs) m) (scratch : Layout count m)
    (away : before src scratch) (storeFree : before scratch store) (inputFree : before src store) : Body m :=
  .seq (registers (fun i => embedding store ((StoreFrame.store 64 cs).register i))
    (BankProgram.encodeValue 520 []) (List.finRange 15)) (install p (table cs src store scratch away storeFree inputFree))

private theorem together (first second : Body m) (f h g : Frame m)
    (runFirst : run first f=some h) (runSecond : run second h=some g) :
    run (first.seq second) f=some g := by rw [run,runFirst]; exact runSecond

attribute [local irreducible] registers install
private theorem after_registers (p : Ports n) (t : Table n m)
    (reg : Fin 15 → Layout w m) (slot : Fin 64 → Fin cs → Layout w m) (v : Frame w) (f : Frame m)
    (distinct : ∀ i j, i≠j → before (reg i) (reg j)) (readOnly : ∀ i, before t.source (reg i))
    (regScratch : ∀ i, before (reg i) t.scratch) (regBank : ∀ i j, before (reg i) (t.entry j))
    (slotScratch : ∀ b j, before (slot b j) t.scratch) (slotBank : ∀ b j i, before (slot b j) (t.entry i))
    (slotReg : ∀ b j i, before (slot b j) (reg i)) :
    ∃ g, run ((registers reg v (List.finRange 15)).seq (install p t)) f=some g ∧ t.source.get g=t.source.get f ∧
      (∀ i, bits ((t.entry i).get g)=expected p i (t.source.get f)) ∧
      (∀ i, (reg i).get g=v) ∧ (∀ b j, (slot b j).get g=(slot b j).get f) := by
  obtain ⟨h,ran,regs,unchanged⟩ := reset_registers reg v (List.finRange 15) f distinct
  have read : t.source.get h = t.source.get f := by
    funext j
    exact unchanged _ (fun i _ => readOnly i j)
  obtain ⟨g,done_,source,configs,rest⟩ := install_eq p t h
  refine ⟨g,together _ _ f h g ran done_,source.trans read,?_,?_,?_⟩
  · intro i; exact (configs i).trans (congrArg (expected p i) read)
  · intro i
    have known := regs i
    simp only [List.mem_finRange,if_true] at known
    refine Eq.trans ?_ known
    funext j
    exact rest ((reg i).pin j) (regScratch i j) (fun b => regBank i b j)
  · intro b j; funext k
    exact (rest _ (slotScratch b j k) (fun i => slotBank b j i k)).trans
      (unchanged _ (fun i _ => slotReg b j i k))

private theorem inner_free (outer : Layout h m) (inner : Layout w h) (other : Layout k m)
    (away : before other outer) : before (embedding outer inner) other :=
  before_symm _ _ (outside_embedding outer inner other away)

theorem start_eq (p : Ports n) (cs : Nat) (src : Layout n m) (store : Layout (StoreFrame.size 64 cs) m)
    (scratch : Layout count m) (f : Frame m)
    (away : before src scratch) (storeFree : before scratch store) (inputFree : before src store) :
    ∃ g, run (start p cs src store scratch away storeFree inputFree) f = some g ∧ src.get g=src.get f ∧
      (∀ i, bits ((StoreFrame.bankConfig i cs).get (store.get g)) = expected p i (src.get f)) ∧
      (∀ i, ((StoreFrame.store 64 cs).register i).get (store.get g) = BankProgram.encodeValue 520 []) ∧
      (∀ id j, let slot := ((StoreFrame.store 64 cs).bank id).slots j
        slot.get (store.get g) = slot.get (store.get f)) := by
  let t := table cs src store scratch away storeFree inputFree
  let machine := StoreFrame.store 64 cs
  let reg := fun i => embedding store (machine.register i)
  let slot := fun b j => embedding store ((machine.bank b).slots j)
  exact after_registers p t reg slot (BankProgram.encodeValue 520 []) f
    (fun i j h => embedding_before store _ _ (StoreFrame.registers_before 64 cs i j h))
    (fun i => outside_embedding store _ src inputFree)
    (fun i => inner_free store _ scratch storeFree)
    (fun i j => embedding_before store _ _ (StoreFrame.config_register i j cs))
    (fun b j => inner_free store _ scratch storeFree)
    (fun b j i => embedding_before store _ _ (StoreFrame.config_slot b i j))
    (fun b j i => embedding_before store _ _ (before_symm _ _ (StoreFrame.register_slot_before i b j)))

end RegScript.NanoBase.FreshBank
