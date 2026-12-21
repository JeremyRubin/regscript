import RegScript.Nano.Scan.Relative

namespace RegScript.NanoBase.LiveWindow
open ReleaseControl ProgramTokens

/-- The source reader and raw walker address allocated bytes, while
the directory and release scanner address only the live prefix. -/
theorem slice (backing live : Bytes) (pc size : Nat)
    (prefix_ : backing.take live.length=live) (inside : pc+size≤live.length) :
    (backing.drop pc).take size=(live.drop pc).take size := by
  calc
    _ = ((backing.take live.length).drop pc).take size := by
      rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega : size≤live.length-pc)]
    _ = _ := congrArg (fun xs : Bytes => (xs.drop pc).take size) prefix_

theorem decoded (d : Directory) (mode : Bool) (backing live : Bytes) (pc size : Nat)
    (prefix_ : backing.take live.length=live) (inside : pc+size≤live.length) :
    ScanOffsets.parsed pc (ProgramTokens.range (source d mode backing) mode size pc size ⟨0,0⟩ []) =
      ReleaseControl.scan d mode ((live.drop pc).take size) := by
  have length := congrArg List.length prefix_
  simp only [List.length_take] at length
  have fit : pc+size≤backing.length := by omega
  rw [ProgramTokens.window_eq d mode backing pc size fit,ScanOffsets.window_eq d mode backing pc size fit,
    slice backing live pc size prefix_ inside,Scanner.frame_eq]

private theorem accepted_relative (pc : Nat) (r : Parsed) :
    ProgramFrame.accepted (ScanOffsets.parsed pc r)=ProgramFrame.accepted r := by cases r <;> rfl

theorem checked (backing live : Bytes) (length : backing.length=n) (prefix_ : backing.take live.length=live)
    (p : ScanMachine.Ports n k) (d : Directory) (mode : Bool) (f : Frame (ScanMachine.size n k))
    (start len : Fin 32 → Fin k) (pc w : Fin (2^32)) (inside : pc.val+w.val≤live.length)
    (bytes : ∀ i j, (ScanMachine.caller n k).get f (p.program i j)=(backing[i.val]'(by have := i.isLt;omega)).toBitVec.getLsbD j.val)
    (modeEq : (ScanMachine.caller n k).get f p.mode=mode)
    (banks : d.banks.length≤256) (small : d.routines.length<2^32)
    (bankEq : ∀ i, (ScanMachine.caller n k).get f (p.banks i)=d.banks.length.testBit i.val)
    (countEq : ∀ i, (ScanMachine.caller n k).get f (p.routines i)=d.routines.length.testBit i.val)
    (arena : (PinnedWord.value p.used ((ScanMachine.caller n k).get f)).toNat=d.bankBytes)
    (offset : ∀ i, (ScanMachine.caller n k).get f (start i)=pc.val.testBit i.val)
    (extent : ∀ i, (ScanMachine.caller n k).get f (len i)=w.val.testBit i.val) :
    Option.Rel (fun g early => ((ScanMachine.tape n k).inside (RecordTape.table n)).get g =
        ProgramFrame.checkedFrame n (source d mode backing) mode early ∧
        (ScanMachine.caller n k).get g=(ScanMachine.caller n k).get f)
      (run (ScanMachine.window p start len) f)
      (ProgramFrame.accepted (ReleaseControl.scan d mode ((live.drop pc.val).take w.val))) := by
  subst n
  have fit := congrArg List.length prefix_
  simp only [List.length_take] at fit
  rw [←decoded d mode backing live pc w prefix_ inside,accepted_relative]
  apply ScanMachine.window_state _ _ _ _ _ _ _ _ (by omega) bytes modeEq banks small bankEq countEq arena offset extent

end RegScript.NanoBase.LiveWindow
