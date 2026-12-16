import RegScript.NanoValueWidths

namespace RegScript.NanoBase.TapeBytes
open ReleaseControl VM

def stackWidth (k : UInt8) := if k=22 ∨ k=26 then 2 else 3

private theorem stackKinds (k : UInt8) (lo : 22≤k.toNat) (hi : k.toNat≤26) : k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 := by
  have alternatives : k.toNat=22 ∨ k.toNat=23 ∨ k.toNat=24 ∨ k.toNat=25 ∨ k.toNat=26 := by omega
  rcases alternatives with a|b|c|d|e
  · exact .inl (UInt8.toNat_inj.mp a)
  · exact .inr (.inl (UInt8.toNat_inj.mp b))
  · exact .inr (.inr (.inl (UInt8.toNat_inj.mp c)))
  · exact .inr (.inr (.inr (.inl (UInt8.toNat_inj.mp d))))
  · exact .inr (.inr (.inr (.inr (UInt8.toNat_inj.mp e))))

/-- Stack operand widths come from the original ordinary-frame scanner,
including the success override on a nonzero TOALT destination. -/
theorem stackSize (d : Directory) (mode : Bool) (wire : Bytes) (pc len depth w : Nat) (h k : UInt8)
    (args : Bytes) (hdr : h.toNat/16=11) (lo : 22≤k.toNat) (hi : k.toNat≤26)
    (hit : ProgramTokens.source d mode wire pc len depth=.atom w (.ordinary h (k::args))) : w=stackWidth k := by
  have what := stackKinds k lo hi
  have fixed (input : Bytes) : ReleaseControl.policy h k input=
      if h != 176 && k==25 then some .success else Wire.fixed (stackWidth k-1) (k::input) := by
    rcases what with rfl|rfl|rfl|rfl|rfl <;> by_cases def_ : h=176 <;>
      simp [ReleaseControl.policy,Wire.policyFrame,stackWidth,def_] <;>rfl
  have allowed : k.toNat<62 ∧ k≠12 ∧ k≠13 ∧ k≠15 ∧ k≠27 := by rcases what with rfl|rfl|rfl|rfl|rfl <;>decide
  obtain ⟨width,rest,split_⟩ := ordinaryPrefix d mode wire pc len depth w h (k::args) hit
  have read : CompiledScan.read d mode depth h (k::(args++rest))=
      (ReleaseControl.policy h k (args++rest)).map Frame.ordinary := by
    rw [CompiledScan.read_eq,Scanner.frame_eq,classify d mode depth h k _ hdr allowed]
  simp only [ProgramTokens.source,split_,List.cons_append,read,fixed] at hit
  split at hit
  · contradiction
  · cases v : Wire.fixed (stackWidth k-1) (k::(args++rest)) with
    | none => simp [v,ProgramTokens.token] at hit
    | some result =>
      cases result <;> simp only [v,Option.map_some,ProgramTokens.token,reduceCtorEq] at hit
      rename_i words tail
      obtain ⟨size_,_⟩ := ProgramTokens.Token.atom.inj hit
      rw [←size_,fixedLength _ _ _ _ v]
      unfold stackWidth;split <;>decide

end RegScript.NanoBase.TapeBytes
