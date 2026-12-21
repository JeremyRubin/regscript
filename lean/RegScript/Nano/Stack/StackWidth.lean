import RegScript.Nano.Values.ValueWidths

namespace RegScript.NanoBase.TapeBytes
open ReleaseControl VM

/-- The declared-leaf scanner recognizes policy bytes 16–1a (hex) as success
markers for every destination. They cannot enter the instruction tape. -/
theorem noStackAtom (d : Directory) (mode : Bool) (wire : Bytes) (pc len depth w : Nat) (h k : UInt8)
    (args : Bytes) (hdr : h.toNat/16=11) (lo : 22≤k.toNat) (hi : k.toNat≤26) :
    ProgramTokens.source d mode wire pc len depth≠.atom w (.ordinary h (k::args)) := by
  intro hit
  obtain ⟨_,rest,part⟩ := ordinaryPrefix _ _ _ _ _ _ _ _ _ hit
  have dead : policyMarker k.toNat=true := by simp [policyMarker,lo,hi]
  simp only [ProgramTokens.source,part,List.cons_append,CompiledScan.read_eq,Scanner.frame_eq] at hit
  simp [frame,hdr,dead,ProgramTokens.token] at hit

end RegScript.NanoBase.TapeBytes
