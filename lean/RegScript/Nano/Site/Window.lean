import RegScript.Nano.Site.Measure
import RegScript.ReleaseSiteIntervals
import RegScript.ReleaseRepeatBounds

namespace RegScript.NanoBase.WalkSite
open ReleaseControl ReleaseSite ProgramTokens

def geometry : Item → Token
  | .op a args _ => .atom (1+args.length) a
  | .loop count body _ => .loop count body.length
  | .branch c h y no _ => .branch c h y.length no.length

/-- Each node in a certified main range reads exactly the same physical
record from the retained whole-program scanner, at its absolute byte. -/
theorem window_record {d : Directory} {wire : Bytes} {pc depth h tail node}
    (anchor : ProgramTokens.At wire pc (h::tail)) (read : readItem d depth h tail=some node) :
    ProgramTokens.source d false wire pc (h::tail).length depth=geometry node := by
  unfold ProgramTokens.source
  rw [anchor.view]
  simp only [CompiledScan.read_eq,Scanner.frame_eq]
  unfold readItem at read
  cases got : ReleaseControl.frame d false depth h tail with
  | none => rw [got] at read;cases read
  | some fr =>
    rw [got] at read
    cases fr with
    | special a rest =>
      have shape := ReleaseControl.frame_parts d false depth h tail _ got
      have len : rest.length≤tail.length := by
        change tail=tail.take (tail.length-rest.length)++rest at shape
        have sz := congrArg List.length shape;simp only [List.length_append] at sz;omega
      cases read;simp [token,geometry,List.length_take] <;> omega
    | ordinary fr => cases fr <;> cases read <;> rfl

/-- REPEAT's byte after the header is the same count as the one in
the typed scanner record, even inside a nested subrange. -/
theorem window_last {d : Directory} {wire : Bytes} {pc depth h tail last body rest}
    (anchor : ProgramTokens.At wire pc (h::tail)) (read : readItem d depth h tail=some (.loop last body rest)) :
    wire[pc+1]?.getD 0=last := by
  unfold readItem at read
  cases got : ReleaseControl.frame d false depth h tail with
  | none => rw [got] at read;cases read
  | some fr =>
    rw [got] at read
    cases fr with
    | special => cases read
    | ordinary fr =>
      cases fr <;> try cases read
      have first := (ReleaseControl.loop_operands d false depth h last tail body rest got).1
      cases tail with
      | nil => cases first
      | cons b bs =>
        cases first
        obtain ⟨pre,post,rfl,rfl⟩ := anchor
        simp

theorem window_bound {wire s : Bytes} {pc : Nat} (anchor : ProgramTokens.At wire pc s) : pc+s.length≤wire.length := by
  obtain ⟨pre,post,rfl,rfl⟩ := anchor;simp

theorem op_window {d : Directory} {wire : Bytes} {pc depth h tail a args rest}
    (anchor : ProgramTokens.At wire pc (h::tail)) (read : readItem d depth h tail=some (.op a args rest)) :
    ProgramTokens.At wire (pc+1+args.length) rest := by
  have child := anchor.child (h::args) rest [] (by simp [op_span read])
  simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 args.length] using child

theorem branch_windows {d : Directory} {wire : Bytes} {pc depth h tail c w yes no rest}
    (anchor : ProgramTokens.At wire pc (h::tail)) (read : readItem d depth h tail=some (.branch c w yes no rest)) :
    ProgramTokens.At wire (pc+w) yes ∧ ProgramTokens.At wire (pc+w+yes.length) no ∧
    ProgramTokens.At wire (pc+w+yes.length+no.length) rest := by
  obtain ⟨pre,plen,part⟩ := item_parts read
  have size : (h::pre).length=w := by simp;omega
  have left := anchor.child (h::pre) yes (no++rest) (by simp [part,List.append_assoc])
  have right := anchor.child ((h::pre)++yes) no rest (by simp [part,List.append_assoc])
  have suffix := anchor.child (((h::pre)++yes)++no) rest [] (by simp [part,List.append_assoc])
  simpa only [List.length_append,size,Nat.add_assoc] using And.intro left (And.intro right suffix)

theorem loop_windows {d : Directory} {wire : Bytes} {pc depth h tail c body rest}
    (anchor : ProgramTokens.At wire pc (h::tail)) (read : readItem d depth h tail=some (.loop c body rest)) :
    ProgramTokens.At wire (pc+3) body ∧ ProgramTokens.At wire (pc+3+body.length) rest := by
  obtain ⟨pre,plen,part⟩ := item_parts read
  have size : (h::pre).length=3 := by simp;omega
  have inner := anchor.child (h::pre) body rest (by simp [part,List.append_assoc])
  have suffix := anchor.child ((h::pre)++body) rest [] (by simp [part,List.append_assoc])
  simpa only [List.length_append,size,Nat.add_assoc] using And.intro inner suffix

end RegScript.NanoBase.WalkSite
