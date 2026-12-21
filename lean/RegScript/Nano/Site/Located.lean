import RegScript.Nano.Site.Focus

namespace RegScript.NanoBase.WalkSite
open ReleaseControl ReleaseSite ProgramTokens ControlBranch TapeWalk OperandFrame

/-- Every executed main atom has the release signature-site coordinate
on the mounted scanner frame. The register write is checked at 32 bits,
and no other input or scratch pin changes. -/
theorem plan_release (d : Directory) (wire : Bytes) (base target : Nat) (code : List Instr) (ords : List Nat)
    (p : Pins n m) (size : wire.length=n) (start len : Fin 32 → Fin m) (out : Layout 32 m) (f : Frame m)
    (ord : Nat → Nat) (parsed : ReleaseControl.scan d false d.main=.code code)
    (anchor : ProgramTokens.At wire base d.main) (hit : Focus target ords code)
    (live : Native.Layout.Slots ord 0 ords)
    (physical : Readable p out f (ProgramTokens.source d false wire) (byteValue wire) ord)
    (position : number f start=base) (length : number f len=d.main.length) :
    run (lower (plan p start len (base+target) out)) f = (ReleaseSite.siteAt d ords.reverse target).bind fun v =>
      if v<2^32 then some (out.put f (siteBits v)) else none := by
  subst n
  have s := mainShape d parsed
  have inside := s.focus_inside hit
  have gen := focus_eq s wire base ord d.main.length target ords (by simpa using anchor) (Nat.le_refl _) live hit
  obtain ⟨v,walked,numbered⟩ := gen
  have at_ := ReleaseSite.siteAt_eq d code parsed ords.reverse target
  simp only [VM.ExecFrame.siteAt,List.reverse_reverse] at at_
  rw [numbered] at at_
  have bound := window_bound anchor
  have tally := measure_eq p out f (ProgramTokens.source d false wire) (byteValue wire) ord physical
    d.main.length base d.main.length 0 1 (some (base+target)) (by decide) 0 (by decide)
  change walk d wire ord d.main.length base d.main.length 0 1 (some (base+target))=some v at walked
  unfold walk at walked
  rw [walked] at tally
  change (CandidateProbe.bits fun i => f (start i)).toNat=base at position
  change (CandidateProbe.bits fun i => f (len i)).toNat=d.main.length at length
  simp only [correct,plan,eval,position,length,if_pos (show base≤wire.length by omega),
    if_pos (show d.main.length≤wire.length-base by omega),if_pos (show base≤base+target ∧ base+target<base+d.main.length by omega),
    setWord,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some,at_]
  rw [show (fun i : Fin 32 => (0 : Nat).testBit i.val)=siteBits 0 from rfl]
  simp only [Option.bind_some,Nat.zero_add] at tally
  exact tally

end RegScript.NanoBase.WalkSite
