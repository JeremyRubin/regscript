import RegScript.Nano.Scan.Machine
import RegScript.Nano.Scan.Offsets

namespace RegScript.NanoBase.ScanMachine
open ReleaseControl

/-- Typed opcodes and operand sites observed through the shared scanner
have the exact local offsets of a standalone main/definition scan. -/
theorem relative_eq {bs : Bytes} (p : Ports bs.length k) (d : Directory) (mode : Option Nat)
    (f : Frame (size bs.length k)) (start len : Fin 32 → Fin k) (pc w : Fin (2^32))
    (bytes : ∀ i j, (caller bs.length k).get f (p.program i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : (caller bs.length k).get f p.mode=mode.isSome)
    (live : ScanInput.Live p ((caller bs.length k).get f) d) (position : ∀ a, mode=some a → a=pc.val)
    (offset : ∀ i, (caller bs.length k).get f (start i)=pc.val.testBit i.val)
    (extent : ∀ i, (caller bs.length k).get f (len i)=w.val.testBit i.val) :
    ScanOffsets.parsed pc (ProgramFrame.windowResult bs.length ((tape bs.length k).inside (RecordTape.table bs.length))
      (ProgramTokens.source d mode bs) mode.isSome pc w (run (window p start len) f)) =
      if pc.val+w.val≤bs.length then scan d mode ((bs.drop pc.val).take w.val) Scanner.frame else .invalid := by
  rw [window_eq p d mode f start len pc w bytes modeEq live position offset extent]
  split
  · exact ScanOffsets.window_eq _ _ _ _ _ ‹_›
  · rfl

end RegScript.NanoBase.ScanMachine
