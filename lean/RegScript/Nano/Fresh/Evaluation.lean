import RegScript.Nano.Fresh.Store
import RegScript.Nano.Storage.PinRegion

namespace RegScript.NanoBase.FreshBank
open CandidateProbe OperandFrame

private def layer (regions : α → Layout w n) (values : α → Frame w) (fallback : Frame n) : List α → Frame n
  | [] => fallback
  | i::is => (regions i).put (layer regions values fallback is) (values i)

private def indexedLayer (regions : α → Layout w n) (values : α → Frame w) (fallback : Frame n) :
    List α → PinStore n
  | [] => PinStore.ofFrame fallback
  | i::is =>
    let tail := indexedLayer regions values fallback is
    let l := regions i
    PinRegion.update (l.put tail.read (values i)) [.layout l] tail

private theorem indexedLayer_eq (regions : α → Layout w n) (values : α → Frame w) (fallback : Frame n) (is : List α) :
    (indexedLayer regions values fallback is).read = layer regions values fallback is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    unfold indexedLayer
    rw [PinRegion.update_eq,ih]
    · rfl
    · intro j miss
      simp [Layout.put,PinRegion.local_none (l := regions i) (miss _ (by simp))]

private theorem layer_pin (regions : α → Layout w n) (values : α → Frame w) (fallback g : Frame n) (is : List α) (j : Fin n)
    (rows : ∀ i∈is, (regions i).get g=values i) (outside : (∀ i∈is, (regions i).localPin j=none) → fallback j=g j) :
    layer regions values fallback is j=g j := by
  induction is with
  | nil => exact outside (by simp)
  | cons i is ih =>
    change (match (regions i).localPin j with | some x => values i x | none => layer regions values fallback is j)=g j
    cases here : (regions i).localPin j with
    | some k => exact (congrFun (rows i List.mem_cons_self) k).symm.trans (congrArg g ((regions i).pin_read j k here))
    | none =>
      apply ih (fun k mem => rows k (List.mem_cons_of_mem _ mem))
      intro miss
      apply outside
      intro k mem
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact here
      · exact miss k inTail

/-- Replace all 64 public descriptor words at once. Only a read of
internal parser scratch can force the original scalar gate execution. -/
private def installedStore (p : Ports n) (t : Table n m) (f : Frame m) : PinStore m :=
  let original := Thunk.mk fun _ => run (install p t) f
  let fallback := fun j => if (t.scratch.localPin j).isSome then
    match original.get with | some g => g j | none => false else f j
  let values := fun i : Fin 64 => let x := expected p i (t.source.get f); fun (k : Fin 140) => x.getLsbD k.val
  indexedLayer t.entry values fallback (List.finRange 64)

private def installFrame (p : Ports n) (t : Table n m) (f : Frame m) : Frame m :=
  (installedStore p t f).read

private theorem installFrame_eq (p : Ports n) (t : Table n m) (f : Frame m) : run (install p t) f=some (installFrame p t f) := by
  obtain ⟨g,ran,_,headers,other⟩ := install_eq p t f
  simp only [ran,installFrame,installedStore,indexedLayer_eq]
  apply congrArg some; symm; funext j
  apply layer_pin
  · intro i _;funext k
    exact (bits_at ((t.entry i).get g) k).symm.trans (congrArg (fun v => v.getLsbD k.val) (headers i))
  · intro unknown
    cases scratch : t.scratch.localPin j with
    | none => exact (other _ scratch (fun i => unknown i (List.mem_finRange i))).symm
    | some q => rfl

private def cleared (reg : Fin 15 → Layout w m) (v : Frame w) : List (Fin 15) → Frame m → Frame m
  | [],f => f
  | i::is,f => cleared reg v is ((reg i).put f v)

private theorem cleared_eq (reg : Fin 15 → Layout w m) (v : Frame w) (is : List (Fin 15)) (f : Frame m) :
    run (registers reg v is) f=some (cleared reg v is f) := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih => rw [registers,run,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some];exact ih _

def startFrame (p : Ports n) (t : Table n m) (cs : Nat) (store : Layout (StoreFrame.size 64 cs) m) (f : Frame m) :=
  installFrame p t (cleared (fun i => embedding store ((StoreFrame.store 64 cs).register i)) (BankProgram.encodeValue 520 []) (List.finRange 15) f)

private def clearStore (reg : Fin 15 → Layout w m) (v : Frame w) : List (Fin 15) → PinStore m → PinStore m
  | [], s => s
  | i::is, s =>
    let l := reg i
    clearStore reg v is (PinRegion.update (l.put s.read v) [.layout l] s)

private theorem clearStore_eq (reg : Fin 15 → Layout w m) (v : Frame w) (is : List (Fin 15)) (s : PinStore m) :
    (clearStore reg v is s).read = cleared reg v is s.read := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    unfold clearStore cleared
    rw [ih,PinRegion.update_eq]
    intro j miss
    simp [Layout.put,PinRegion.local_none (l := reg i) (miss _ (by simp))]

/-- Construct the bank index before returning a function of the queried pin. -/
def startResult (p : Ports n) (t : Table n m) (cs : Nat) (store : Layout (StoreFrame.size 64 cs) m) (f : Frame m) :
    Option (Frame m) :=
  let initial := clearStore (fun i => embedding store ((StoreFrame.store 64 cs).register i))
    (BankProgram.encodeValue 520 []) (List.finRange 15) (PinStore.ofFrame f)
  some (installedStore p t initial.read).read

theorem startResult_eq (p : Ports n) (t : Table n m) (cs : Nat) (store : Layout (StoreFrame.size 64 cs) m) (f : Frame m) :
    startResult p t cs store f=some (startFrame p t cs store f) := by
  unfold startResult
  dsimp only
  rw [clearStore_eq, PinStore.read_ofFrame]
  rfl

theorem startFrame_eq (p : Ports n) (cs : Nat) (src : Layout n m) (store : Layout (StoreFrame.size 64 cs) m)
    (scratch : Layout count m) (away : before src scratch) (free : before scratch store) (disjoint : before src store) (f : Frame m) :
    run (start p cs src store scratch away free disjoint) f=some (startFrame p (table cs src store scratch away free disjoint) cs store f) := by
  rw [start,run,cleared_eq,Option.bind_some];exact installFrame_eq ..

end RegScript.NanoBase.FreshBank
