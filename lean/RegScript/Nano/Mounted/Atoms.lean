import RegScript.Nano.Mounted.Numbers
import RegScript.Nano.Values.ValueWidths

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe CursorState OperandFrame PresentedExecution TapeRefinement TapeWalk ReleaseControl

private abbrev cs := RawSpend.cells

private theorem atSource (f : Frame (M s extra)) (j : Nat) :
    octet f ((ports s extra).bytes j) =
      octet ((MountedSeed.scan s extra).get f) (PresentedWalk.wire s j) := by
  simp only [ports,PresentedWalk.pins,MountedSeed.scan,octet,Layout.get]

private theorem fields (h k : UInt8) (args : Bytes) (load : Nat → UInt8)
    (pins : ∀ j (hj : j<(h::k::args).length),load j=(h::k::args)[j]) :
    load 0=h ∧ load 1=k ∧ ∀ j (hj : j<args.length), load (2+j)=args[j] :=
  ⟨pins 0 (by simp),pins 1 (by simp),fun j hj => by
    have read := pins (2+j) (by simp;omega)
    simpa [Nat.add_comm 2 j] using read⟩

private theorem operands1 (args : Bytes) (load : Nat → UInt8) (n : args.length=1)
    (pins : ∀ j (hj : j<args.length),load (2+j)=args[j]) : args=[load 2] := by
  match args with
  | [a] => exact congrArg (fun x => [x]) (pins 0 (by simp)).symm
  | [] | _::_::_ => simp at n

private theorem operands2 (args : Bytes) (load : Nat → UInt8) (n : args.length=2)
    (pins : ∀ j (hj : j<args.length),load (2+j)=args[j]) : args=[load 2,load 3] := by
  match args with
  | [a,b] => rw [pins 0 (by simp),pins 1 (by simp)]; rfl
  | [] | [_] | _::_::_::_ => simp at n

private theorem operands3 (args : Bytes) (load : Nat → UInt8) (n : args.length=3)
    (pins : ∀ j (hj : j<args.length),load (2+j)=args[j]) : args=[load 2,load 3,load 4] := by
  match args with
  | [a,b,c] => rw [pins 0 (by simp),pins 1 (by simp),pins 2 (by simp)]; rfl
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at n

private theorem policyPositionIndependent (host : ReleaseMachine.Host) (os : List Nat) (pc offset : Nat) (h k : UInt8)
    (args : Bytes) (st : ReleaseMachine.State) (hdr : h.toNat/16=11) :
    ReleaseMachine.sourceOrdinary host os pc h (k::args) st=ReleaseMachine.ordinary host os offset h (k::args) st := by
  have family : (ReleaseMachine.family h).val=11 := hdr
  simp only [ReleaseMachine.sourceOrdinary_eq,ReleaseMachine.ordinary,ReleaseMachine.execute,family,if_true]
  rfl

/-- Execute the actual decoded atom from a bounded main or routine range,
including the wire dispatcher, operand bytes and instruction offset. -/
theorem ordinaryAtom (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (host : ReleaseMachine.Host) (op : OrdinaryRow.Op) (h : UInt8) (args : Bytes) (pc len w ifs offset : Nat)
    (ops : TapeWalk.Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (start : holds i refs os f st) (positioned : Positioned (ports s extra) origin pc len os f)
    (header : h.toNat/16=11) (token : reader i pc len refs.length=.atom w (.ordinary h (OrdinaryRow.opcode op::args)))
    (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra) ∧
      before slot (PresentedWalk.rowWork s 64 cs (workspace extra)))
    (scalar : op=.size → args ≠ [15]) :
    Option.Rel (holds i refs os)
      (ControlBranch.eval (TapeWalk.atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (OrdinaryRow.opcode op::args) st) := by
  let k := OrdinaryRow.opcode op
  have allowed : k.toNat<64 := by
    cases op with
    | bytes b => cases b <;> decide
    | logic b => cases b <;> decide
    | _ => decide
  let load := fun j => octet f ((ports s extra).bytes (pc+j))
  obtain ⟨count,pin⟩ := ordinaryPins i refs os f st start token
  obtain ⟨hdr,kind,sel⟩ := fields h k args load pin
  simp only [List.length_cons] at count
  have wide := TapeBytes.ordinarySize _ _ _ _ _ _ _ h op args header token
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ f h k (by simpa only [load,Nat.add_zero] using hdr) kind header (.inl allowed)]
  have arg : args=WalkOrdinary.operandBytes (PresentedWalk.ordinaryPorts s 64 cs (workspace extra)) op pc f [] := by
    have source (j : Nat) : load j =
        octet ((MountedSeed.scan s extra).get f) (PresentedWalk.wire s (pc+j)) := atSource f _
    simp only [WalkOrdinary.operandBytes,PresentedWalk.ordinaryPorts,MountedSeed.scan] at source ⊢
    rw [←source 2,←source 3]
    cases two : OrdinaryRow.binary op <;> simp only [two,if_false,if_true,Bool.false_eq_true] at wide ⊢
    · apply operands1 args load _ sel
      omega
    · apply operands2 args load _ sel
      omega
  rw [←policyPositionIndependent host os pc offset h k _ st header,arg]
  apply ordinary i refs os f st host op h pc w ops start positioned header wide borrow
  intro isSize program
  apply scalar isSize
  subst op
  simp only [WalkOrdinary.operandBytes,OrdinaryRow.binary,Bool.false_eq_true,if_false] at arg
  exact arg.trans (congrArg (fun x => [x]) program)

theorem numericAtom (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (host : ReleaseMachine.Host) (h k : UInt8) (num : WalkArithmetic.handles k.toNat) (args : Bytes) (pc len w ifs offset : Nat)
    (ops : TapeWalk.Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (start : holds i refs os f st) (positioned : Positioned (ports s extra) origin pc len os f)
    (header : h.toNat/16=11) (token : reader i pc len refs.length=.atom w (.ordinary h (k::args)))
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) :
    Option.Rel (holds i refs os)
      (ControlBranch.eval (TapeWalk.atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (k::args) st) := by
  have allowed : k.toNat<64 := by
    rcases num with x|x|x|x|x <;> omega
  let load := fun j => octet f ((ports s extra).bytes (pc+j))
  obtain ⟨count,pin⟩ := ordinaryPins i refs os f st start token
  obtain ⟨hdr,kind,sel⟩ := fields h k args load pin
  simp only [List.length_cons] at count
  have wide := TapeBytes.numericSize _ _ _ _ _ _ _ h k args header num token
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ f h k (by simpa only [load,Nat.add_zero] using hdr) kind header (.inl allowed)]
  have arg : args=WalkArithmetic.operands (WalkArithmetic.decoded (PresentedWalk.wire s) h k pc ((MountedSeed.scan s extra).get f)) [] := by
    by_cases mul : k=32
    · simp only [if_pos mul] at wide
      exact (operands3 args load (by omega) sel).trans (by simp only [WalkArithmetic.operands,WalkArithmetic.decoded,WalkArithmetic.selectors,if_pos mul,load,atSource])
    · simp only [if_neg mul] at wide
      exact (operands2 args load (by omega) sel).trans (by simp only [WalkArithmetic.operands,WalkArithmetic.decoded,WalkArithmetic.selectors,if_neg mul,load,atSource])
  rw [←policyPositionIndependent host os pc offset h k _ st header,arg]
  exact arithmetic i refs os f st host k h num pc w ops start positioned header wide borrow

end RegScript.NanoBase.MountedTrace
