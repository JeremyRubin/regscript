import RegScript.Nano.Values.ValueWidths

namespace RegScript.NanoBase.TapeBytes
open ReleaseControl VM

/-- The declared-leaf scanner recognizes policy bytes 18–1a (hex) as success
markers for every destination. They cannot enter the instruction tape. -/
theorem noStackAtom (d : Directory) (mode : Option Nat) (wire : Bytes) (pc len depth w : Nat) (h k : UInt8)
    (args : Bytes) (hdr : h.toNat/16=11) (lo : 24≤k.toNat) (hi : k.toNat≤26) :
    ProgramTokens.source d mode wire pc len depth≠.atom w (.ordinary h (k::args)) := by
  intro hit
  obtain ⟨_,rest,part⟩ := ordinaryPrefix _ _ _ _ _ _ _ _ _ hit
  have dead : policyMarker k.toNat=true := by
    have range : k.toNat=24 ∨ k.toNat=25 ∨ k.toNat=26 := by omega
    rcases range with e|e|e <;> rw [e] <;> decide
  simp only [ProgramTokens.source,part,List.cons_append,CompiledScan.read_eq,Scanner.frame_eq] at hit
  have call : h ≠ 92 := by intro e; subst h; contradiction
  have invoke : h ≠ 94 := by intro e; subst h; contradiction
  have batch : h ≠ 93 := by intro e; subst h; contradiction
  have cond : h ≠ 83 := by intro e; subst h; contradiction
  simp [frame,hdr,dead,ProgramTokens.token,call,invoke,batch,cond] at hit

end RegScript.NanoBase.TapeBytes
