import RegScript.Nano.Walk.Arithmetic

namespace RegScript.NanoBase.WalkArithmetic
open ArithmeticCall OperandFrame CandidateProbe ReleaseMachine

def decoded (wire : UlebSelect.BytePins n) (h k : UInt8) (pc : Nat) (f : Frame n) : Args :=
  ⟨k,octet f (wire (pc+(if k=32 then 3 else 2))),octet f (wire (pc+(if k=32 then 4 else 3))),
    (h.toNat%16).toUInt8,if k=32 then octet f (wire (pc+2)) else 0⟩

private theorem lane_eq (wire : UlebSelect.BytePins n) (h k : UInt8) (pc : Nat) (f : Frame n)
    (r : Fin 5) (i : Fin 8) :
    (lane wire h k pc (Compile.wire r i)).read f=
      ((decoded wire h k pc f).bytes (r.castLE (by decide))).toBitVec.getLsbD i.val := by
  have idx : (Compile.wire r i).val/8=r.val := by have := i.isLt;change (r.val*8+i.val)/8=r.val;omega
  have bit : (⟨(Compile.wire r i).val%8,by omega⟩ : Fin 8)=i := by
    apply Fin.ext;have := i.isLt;change (r.val*8+i.val)%8=i.val;omega
  simp only [lane,idx,bit]
  rcases r with ⟨r,rr⟩
  match r with
  | 0 | 3 => rfl
  | 1 | 2 => exact (octet_at ..).symm
  | 4 =>
    change (if k=32 then Source.pin (wire (pc+2) i) else .literal false).read f =
      (if k=32 then octet f (wire (pc+2)) else (0 : UInt8)).toBitVec.getLsbD i.val
    by_cases mul : k=32
    · simp only [mul,if_true,Source.read];exact (octet_at ..).symm
    · simp [mul,Source.read]
  | _+5 => omega

structure Ready (bs cs : Nat) (f : Frame (StoreFrame.size bs cs)) (st : State) (ord : Option Nat) : Prop where
  store : StoreHolds (StoreFrame.store bs cs) f st
  counters : ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get f))=ExecMeter.ofState st
  ordinal : (if f (StoreFrame.ordinalPresent bs cs) then some (number f (StoreFrame.ordinal bs cs)) else none)=ord

def fields (bs cs : Nat) (f : Frame (StoreFrame.size bs cs)) (a : Args) :=
  ∀ i : Fin 16,i.val<5 → number f (StoreFrame.instructionByte bs cs i)=(a.bytes i).toNat

theorem loaded (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (h k : UInt8) (pc : Nat) (f g : Frame m) (st : State) (ord : Option Nat)
    (away : before src ((machine block).inside (StoreFrame.argumentLayout bs cs)))
    (live : Ready bs cs ((machine block).get f) st ord) (ok : run (prepare src wire block h k pc) f=some g) :
    Ready bs cs ((machine block).get g) st ord ∧ fields bs cs ((machine block).get g) (decoded wire h k pc (src.get f)) := by
  let s := machine block
  let args := StoreFrame.argumentLayout bs cs
  let value := fun i => (lane wire h k pc i).read (src.get f)
  have write : run (prepare src wire block h k pc) f=some ((s.inside args).put f value) := prepare_eq src wire block h k pc f away
  have local_ : s.get g=args.put (s.get f) value := by
    rw [←Option.some.inj (write.symm.trans ok),Layout.inside_put,Layout.get_put]
  have keeps (j) (outside : args.localPin j=none) : s.get g j=s.get f j := by rw [local_];simp [Layout.put,outside]
  have ctr : (StoreFrame.counters bs cs).get (s.get g)=(StoreFrame.counters bs cs).get (s.get f) :=
    funext fun i => keeps _ (StoreFrame.arguments_counter bs cs i)
  have ordBits : number (s.get g) (StoreFrame.ordinal bs cs)=number (s.get f) (StoreFrame.ordinal bs cs) :=
    congrArg (fun p : Frame 64 => (bits p).toNat) (funext (fun i => keeps _ (StoreFrame.arguments_ordinal bs cs i)))
  refine ⟨⟨StoreFrame.after_arguments bs cs _ _ _ live.store keeps,?_,?_⟩,?_⟩
  · rw [show (machine block).get g=s.get g from rfl,ctr];exact live.counters
  · change (if s.get g _ then some (number (s.get g) _) else none)=ord
    rw [keeps _ (StoreFrame.arguments_present bs cs),ordBits];exact live.ordinal
  · intro i hi
    let a := decoded wire h k pc (src.get f)
    apply number_of _ _ _ (a.bytes i).toNat_lt
    intro j
    let r : Fin 5 := ⟨i.val,hi⟩
    have cast : r.castLE (by decide : 5≤16)=i := Fin.ext rfl
    have pin := StoreFrame.argumentPin bs cs r j
    rw [cast] at pin
    change s.get g ((StoreFrame.instructionLayout bs cs i).pin j)=_
    rw [←pin]
    change s.get g (args.pin (Compile.wire r j))=_
    rw [local_]
    exact (congrFun (args.get_put (s.get f) value) (Compile.wire r j)).trans (lane_eq wire h k pc (src.get f) r j)

end RegScript.NanoBase.WalkArithmetic
