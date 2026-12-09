import RegScript.NativeExecuteWindows
import RegScript.ScanEquation

namespace RegScript.Native.Execute
open Wire

private theorem complete_both {a b : PreflightResult} (ok : a.continueWith b = .complete) :
    a = .complete ∧ b = .complete := by
  cases a <;> simp_all [PreflightResult.continueWith]

private theorem loop_parts {wire h tail count body rest pc hi} (win : Window wire pc hi)
    (bytes : rangeBytes wire pc hi = h :: tail) (parsed : frame h tail = some (.loop count body rest)) :
    rangeBytes wire (pc + 3) (pc + 3 + body.length) = body ∧
      rangeBytes wire (pc + 3 + body.length) hi = rest := by
  obtain ⟨pre, width, part⟩ := frame_partitions _ _ _ parsed
  obtain ⟨_, afterHeader, within⟩ := rangeBytes_split wire pc hi (h :: pre) (body ++ rest)
    win.bounds.1 win.bounds.2 (by simpa [part] using bytes)
  simp only [List.length_cons,width] at afterHeader within
  have := rangeBytes_split _ _ _ _ _ within win.bounds.2 afterHeader
  exact ⟨this.1,this.2.1⟩

private theorem branch_parts {wire h tail sel width yes no rest pc hi} (win : Window wire pc hi)
    (bytes : rangeBytes wire pc hi = h :: tail) (parsed : frame h tail = some (.branch sel width yes no rest)) :
    rangeBytes wire (pc + width) (pc + width + yes.length) = yes ∧
    rangeBytes wire (pc + width + yes.length) (pc + width + yes.length + no.length) = no ∧
    rangeBytes wire (pc + width + yes.length + no.length) hi = rest := by
  obtain ⟨pre, n, part⟩ := frame_partitions _ _ _ parsed
  obtain ⟨_, afterHeader, within⟩ := rangeBytes_split wire pc hi (h :: pre) (yes ++ no ++ rest)
    win.bounds.1 win.bounds.2 (by simpa [part,List.append_assoc] using bytes)
  have bytesWidth : (h :: pre).length = width := by simp; omega
  rw [bytesWidth] at afterHeader within
  rw [List.append_assoc] at afterHeader
  obtain ⟨y, afterYes, fits⟩ := rangeBytes_split _ _ _ _ _ within win.bounds.2 afterHeader
  obtain ⟨n, afterNo, _⟩ := rangeBytes_split _ _ _ _ _ fits win.bounds.2 afterYes
  exact ⟨y,n,afterNo⟩

private def Frame.partsComplete (i d : Nat) : Frame → Prop
  | .success => False
  | .op _ rest => scanPart i d rest = .complete
  | .loop _ body rest => scanPart i (d+1) body = .complete ∧ scanPart i d rest = .complete
  | .branch _ _ yes no rest =>
    scanPart (i+1) d yes = .complete ∧ scanPart (i+1) d no = .complete ∧ scanPart i d rest = .complete

private theorem frame_complete {i d h tail fr}
    (win : scanPart i d (h :: tail) = .complete) (parsed : frame h tail = some fr) :
    Frame.partsComplete i d fr := by
  rw [scanPart_cons,parsed] at win
  cases fr with
  | success => contradiction
  | op => exact win
  | loop =>
    dsimp only at win
    split at win <;> first | contradiction | exact complete_both win
  | branch =>
    dsimp only at win
    split at win <;> try contradiction
    obtain ⟨left, others⟩ := complete_both win
    exact ⟨left,complete_both others⟩

/-- Every physical suffix, branch arm, and repeat body produced by
framing an admitted script was itself completely scanned. -/
theorem Window.scanned {wire code pc hi} (win : Window wire pc hi)
    (program : scan wire = .program code) :
    ∃ i d, scanPart i d (rangeBytes wire pc hi) = .complete := by
  induction win with
  | root =>
    refine ⟨0,0,?_⟩
    simp only [rangeBytes,Nat.sub_zero,List.drop_zero,List.take_length]
    change preflight wire = .complete
    rw [preflight_eq,program]; rfl
  | op parent bytes parsed ih =>
    obtain ⟨i,d,good⟩ := ih
    rw [bytes] at good
    have part := frame_partitions _ _ _ parsed
    rename_i pc hi header tail args rest
    change _ = args ++ rest at part
    obtain ⟨_, remaining, _⟩ := rangeBytes_split wire pc hi (header :: args) rest parent.bounds.1 parent.bounds.2
      (by simpa [part] using bytes)
    refine ⟨i,d,?_⟩
    rw [show pc + 1 + args.length = pc + (header :: args).length by simp; omega, remaining]
    exact frame_complete good parsed
  | loopBody parent bytes parsed ih | loopRest parent bytes parsed ih =>
    obtain ⟨i,d,good⟩ := ih
    rw [bytes] at good
    obtain ⟨body,rest⟩ := loop_parts parent bytes parsed
    obtain ⟨a,b⟩ := frame_complete good parsed
    first | exact ⟨_,_,body ▸ a⟩ | exact ⟨_,_,rest ▸ b⟩
  | branchYes parent bytes parsed ih | branchNo parent bytes parsed ih | branchRest parent bytes parsed ih =>
    obtain ⟨i,d,good⟩ := ih
    rw [bytes] at good
    obtain ⟨yes,no,rest⟩ := branch_parts parent bytes parsed
    obtain ⟨a,b,z⟩ := frame_complete good parsed
    first | exact ⟨_,_,yes ▸ a⟩ | exact ⟨_,_,no ▸ b⟩ | exact ⟨_,_,rest ▸ z⟩

/-- Per-opcode reverse coverage suffices for every syntactic window of a
successfully decoded byte string. No predicate on the witness is needed. -/
theorem Window.covered {wire code pc hi} (win : Window wire pc hi) (program : scan wire = .program code)
    (P : UInt8 → Bytes → Prop)
    (ordinary : ∀ h tail args rest, frame h tail = some (.op args rest) → P h args)
    {h tail} (bytes : rangeBytes wire pc hi = h :: tail) :
    ∃ fr, frame h tail = some fr ∧ match fr with
      | .op args _ => P h args
      | .branch .. | .loop .. => True
      | .success => False := by
  obtain ⟨i,d,good⟩ := win.scanned program
  rw [bytes,scanPart_cons] at good
  cases parsed : frame h tail with
  | none => simp [parsed] at good
  | some fr =>
    refine ⟨fr,rfl,?_⟩
    cases fr with
    | success => simp [parsed] at good
    | op args rest => exact ordinary h tail args rest parsed
    | branch | loop => trivial

end RegScript.Native.Execute
