import RegScript.NanoFreshStore

namespace RegScript.NanoBase.FreshBank
open CandidateProbe OperandFrame

private def layer (regions : α → Layout w n) (values : α → Frame w) (fallback : Frame n) : List α → Frame n
  | [] => fallback
  | i::is => (regions i).put (layer regions values fallback is) (values i)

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
private def installFrame (p : Ports n) (t : Table n m) (f : Frame m) : Frame m :=
  let original := Thunk.mk fun _ => run (install p t) f
  let fallback := fun j => if (t.scratch.localPin j).isSome then
    match original.get with | some g => g j | none => false else f j
  let values := fun i : Fin 64 => let x := expected p i (t.source.get f); fun (k : Fin 140) => x.getLsbD k.val
  layer t.entry values fallback (List.finRange 64)

private theorem installFrame_eq (p : Ports n) (t : Table n m) (f : Frame m) : run (install p t) f=some (installFrame p t f) := by
  obtain ⟨g,ran,_,headers,other⟩ := install_eq p t f
  rw [ran]
  apply congrArg some; symm; funext j
  apply layer_pin
  · intro i _;funext k
    exact (bits_at ((t.entry i).get g) k).symm.trans (congrArg (fun v => v.getLsbD k.val) (headers i))
  · intro unknown
    cases scratch : t.scratch.localPin j with
    | none => exact (other _ scratch (fun i => unknown i (List.mem_finRange i))).symm
    | some q => change (match run (install p t) f with | some u => u j | none => false)=g j;rw [ran]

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

theorem startFrame_eq (p : Ports n) (cs : Nat) (src : Layout n m) (store : Layout (StoreFrame.size 64 cs) m)
    (scratch : Layout count m) (away : before src scratch) (free : before scratch store) (disjoint : before src store) (f : Frame m) :
    run (start p cs src store scratch away free disjoint) f=some (startFrame p (table cs src store scratch away free disjoint) cs store f) := by
  rw [start,run,cleared_eq,Option.bind_some];exact installFrame_eq ..

end RegScript.NanoBase.FreshBank
