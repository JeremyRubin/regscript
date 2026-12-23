import RegScript.Nano.Walk.Ordinary
import RegScript.Nano.Mounted.Arguments

namespace RegScript.NanoBase.WalkOrdinary
open OperandFrame CandidateProbe WalkArithmetic

abbrev slot (bs cs : Nat) (i : Fin 5) := StoreFrame.instructionLayout bs cs (i.castLE (by decide))
def field (bs cs : Nat) (f : Frame (StoreFrame.size bs cs)) (i : Fin 5) := (slot bs cs i).get f

private theorem apart (bs cs : Nat) (i j : Fin 5) (ne : i≠j) : before (slot bs cs i) (slot bs cs j) := by
  intro b
  cases h : (slot bs cs j).localPin ((slot bs cs i).pin b) with
  | none => rfl
  | some a =>
    have pin := (slot bs cs j).pin_read _ _ h
    change (StoreFrame.instructionLayout bs cs _).pin a=(StoreFrame.instructionLayout bs cs _).pin b at pin
    rw [←StoreFrame.argumentPin bs cs j a,←StoreFrame.argumentPin bs cs i b] at pin
    have same := congrArg (StoreFrame.argumentLayout bs cs).localPin pin
    rw [Layout.read_pin,Layout.read_pin,Option.some.injEq] at same
    have eq := congrArg Fin.val same
    change j.val*8+a.val=i.val*8+b.val at eq
    exact False.elim (ne (Fin.ext (by have := a.isLt;have := b.isLt;omega)))

private theorem changed (bs cs : Nat) (i : Fin 5) (f : Frame (StoreFrame.size bs cs)) (v : Frame 8)
    (j : Fin 5) : field bs cs ((slot bs cs i).put f v) j=if j=i then v else field bs cs f j := by
  by_cases same : j=i
  · subst j;simp [field]
  · rw [if_neg same];funext b; simp only [field,Layout.get,Layout.put,apart bs cs j i same b]

theorem readyAfter (bs cs : Nat) (i : Fin 5) (f : Frame (StoreFrame.size bs cs)) (v : Frame 8)
    (st : ReleaseMachine.State) (ord : Option Nat) (ready : Ready bs cs f st ord) :
    Ready bs cs ((slot bs cs i).put f v) st ord := by
  let g := (slot bs cs i).put f v
  let arg := StoreFrame.argumentLayout bs cs
  have keep (j) (off : arg.localPin j=none) : g j=f j := by
    cases pos : (slot bs cs i).localPin j with
    | none => simp [g,Layout.put,pos]
    | some a =>
      have pin := (slot bs cs i).pin_read _ _ pos
      rw [←pin] at off
      change arg.localPin ((StoreFrame.instructionLayout bs cs _).pin a)=none at off
      rw [←StoreFrame.argumentPin bs cs i a] at off
      rw [arg.read_pin] at off;contradiction
  have ctr : (StoreFrame.counters bs cs).get g=(StoreFrame.counters bs cs).get f :=
    funext fun j => keep _ (StoreFrame.arguments_counter bs cs j)
  have ordBits : number g (StoreFrame.ordinal bs cs)=number f (StoreFrame.ordinal bs cs) :=
    congrArg (fun x : Frame 64 => (bits x).toNat) (funext fun j => keep _ (StoreFrame.arguments_ordinal bs cs j))
  exact ⟨StoreFrame.after_arguments bs cs _ _ _ ready.store keep,ctr.symm ▸ ready.counters,
    by change (if g _ then some (number g _) else none)=ord;rw [keep _ (StoreFrame.arguments_present bs cs),ordBits];exact ready.ordinal⟩

def save (p : Ports n m bs cs) (i : Fin 5) (v : Frame 8) (f : Frame m) := (p.store.inside (slot bs cs i)).put f v

private theorem saveStore (p : Ports n m bs cs) (i : Fin 5) (v : Frame 8) (f : Frame m) :
    p.store.get (save p i v f)=(slot bs cs i).put (p.store.get f) v := by simp [save]

private theorem saveSource (p : Ports n m bs cs) (off : before p.source p.store) (i : Fin 5) (v : Frame 8) (f : Frame m) :
    p.source.get (save p i v f)=p.source.get f := by
  unfold save;rw [Layout.inside_put];funext j;simp [Layout.get,Layout.put,off j]

private theorem loaded (p : Ports n m bs cs) (off : before p.source p.store) (i : Fin 5) (pc : Nat) (f : Frame m) :
    run (load p (i.castLE (by decide)) pc) f=some (save p i (fun j => p.source.get f (p.wire pc j)) f) :=
  Layout.load_all p.source _ (by intro j;simp [Layout.inside,off j]) _ f

def raw (p : Ports n m bs cs) (pc : Nat) (f : Frame m) := fun i => p.source.get f (p.wire pc i)

def prepared (p : Ports n m bs cs) (op : OrdinaryRow.Op) (h : UInt8) (pc : Nat) (f : Frame m) :=
  let a := save p 1 (raw p (pc+2) f) f
  let b := if OrdinaryRow.binary op then save p 2 (raw p (pc+3) f) a else a
  save p 3 (fun i => (h.toNat%16).testBit i.val) b

theorem prepare_eq (p : Ports n m bs cs) (off : before p.source p.store) (op : OrdinaryRow.Op)
    (h : UInt8) (pc : Nat) (f : Frame m) : run (prepare p op h pc) f=some (prepared p op h pc f) := by
  have x (f : Frame m) : run (load p 1 (pc+2)) f=some (save p 1 (raw p (pc+2) f) f) := loaded p off 1 _ _
  have y (f : Frame m) : run (load p 2 (pc+3)) f=some (save p 2 (raw p (pc+3) f) f) := loaded p off 2 _ _
  have same (i : Fin 5) (v : Frame 8) (pc : Nat) : raw p pc (save p i v f)=raw p pc f := by unfold raw;rw [saveSource p off]
  unfold prepare prepareAt prepared
  simp only [run,x,Option.bind_some]
  by_cases two : OrdinaryRow.binary op=true
  · simp only [two,if_true,y,Option.bind_some,Layout.link_eq,Product.constant_eq,Option.map_some,same];rfl
  · simp only [if_neg two,run,Option.bind_some,Layout.link_eq,Product.constant_eq,Option.map_some];rfl

theorem prepared_eq (p : Ports n m bs cs) (op : OrdinaryRow.Op) (h : UInt8) (pc : Nat) (f : Frame m)
    (st : ReleaseMachine.State) (ord : Option Nat) (ready : Ready bs cs (p.store.get f) st ord) :
    let v := p.store.get (prepared p op h pc f)
    Ready bs cs v st ord ∧ number v (StoreFrame.instructionByte bs cs 1)=(octet (p.source.get f) (p.wire (pc+2))).toNat ∧
      (OrdinaryRow.binary op=true → number v (StoreFrame.instructionByte bs cs 2)=(octet (p.source.get f) (p.wire (pc+3))).toNat) ∧
      number v (StoreFrame.instructionByte bs cs 3)=h.toNat%16 := by
  dsimp only
  let numberAt := fun (f : Frame (StoreFrame.size bs cs)) (i : Fin 5) => (bits (field bs cs f i)).toNat
  have charge (f : Frame (StoreFrame.size bs cs)) : number f (StoreFrame.instructionByte bs cs 3)=numberAt f 3 := rfl
  have sx (f : Frame (StoreFrame.size bs cs)) : number f (StoreFrame.instructionByte bs cs 1)=numberAt f 1 := rfl
  have sy (f : Frame (StoreFrame.size bs cs)) : number f (StoreFrame.instructionByte bs cs 2)=numberAt f 2 := rfl
  have nibble : (bits fun i : Fin 8 => (h.toNat%16).testBit i.val).toNat=h.toNat%16 :=
    number_of (fun i : Fin 8 => (h.toNat%16).testBit i.val) id _ (by omega) (fun _ => rfl)
  by_cases two : OrdinaryRow.binary op=true <;> simp only [prepared,two,Bool.false_eq_true,↓reduceIte,saveStore,sx,sy,charge,numberAt,changed]
  · exact ⟨readyAfter _ _ _ _ _ _ _ (readyAfter _ _ _ _ _ _ _ (readyAfter _ _ _ _ _ _ _ ready)),rfl,fun _ => rfl,nibble⟩
  · exact ⟨readyAfter _ _ _ _ _ _ _ (readyAfter _ _ _ _ _ _ _ ready),rfl,fun z => False.elim z,nibble⟩

end RegScript.NanoBase.WalkOrdinary
