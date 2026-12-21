import RegScript.Nano.Presented.Directory

namespace RegScript.NanoBase.PresentedFrame
open CandidateProbe
private theorem component {n m : Nat} (left : Body n) (right : Body m) (a : Frame n) (b : Frame m) (g : Frame (n+m))
    (ran : run (.seq ((Product.right n m).link right) ((Product.left n m).link left)) (Product.pack a b)=some g) :
    run left a=some ((Product.left n m).get g) := by
  rw [run,Product.run_right] at ran
  cases check : run right b with
  | none => rw [check] at ran; cases ran
  | some b' =>
    rw [check,Option.map_some,Option.bind_some,Product.run_left] at ran
    obtain ⟨out,result,rfl⟩ := Option.map_eq_some_iff.mp ran
    rw [Product.left_get]; exact result

private theorem inspected (s : CandidateFrame.Shape) (f g : Frame (CandidateHeader.size s)) (paid : Nat)
    (bound : paid ≤ s.witnessLimit)
    (budget : CandidateFrame.amount s ((CandidateHeader.src s).get f) = min paid 4000001)
    (ran : run (CandidateHeader.body s) f=some g) (c : Candidate.Selected) (h : Compute.Header) (p : Nat)
    (ok : CandidateHeader.observe s g = some (c,h,p)) :
    ∃ rest, Compute.readHeader (c.program.map UInt8.toFin)=some (h,rest) ∧ p=SizedHeader.consumed h := by
  have source := CandidateHeader.body_eq s f paid bound budget
  rw [ran,Option.bind_some,ok] at source
  obtain ⟨candidate,_,res⟩ := Option.bind_eq_some_iff.mp source.symm
  unfold CandidateHeader.result at res
  obtain ⟨⟨head,rest⟩,parsed,done_⟩ := Option.bind_eq_some_iff.mp res
  cases done_; exact ⟨rest,parsed,rfl⟩

theorem header_source (script stream item control : List UInt8) (annex : Option (List UInt8))
    (g : Frame (size (shape script stream item control annex))) (e : ReleaseHost.Envelope)
    (ran : run (body (shape script stream item control annex)) (input script stream item control annex)=some g)
    (seen : observe (shape script stream item control annex) g=some e) :
    let s := shape script stream item control annex
    ∃ h rest, Compute.readHeader (e.program.map UInt8.toFin)=some (h,rest) ∧
      (HeaderFacts.decode (bits fun i => g (headerPin s i))).map
        (fun hdr => (hdr,(bits fun i => g (directoryPin s i)).toNat)) = some (h,SizedHeader.consumed h) := by
  let s := shape script stream item control annex
  let paid := s.candidate.witnessLimit
  let path := control.drop 1
  let src := CandidateHeader.src s.candidate
  let ptr := CandidateFrame.encode item path script paid paid
  let a := src.put (fun _ => false) ptr
  let left := Product.left (CandidateHeader.size s.candidate) (rows s*8)
  have selected : run (CandidateHeader.body s.candidate) a=some (left.get g) :=
    component (CandidateHeader.body s.candidate) _ _ _ _ ran
  have budget : CandidateFrame.amount s.candidate (src.get a)=min paid 4000001 := by
    rw [show src.get a=ptr from src.get_put ..]
    exact (CandidateFrame.encode_eq item path script paid paid).2.2.2
  unfold observe at seen
  obtain ⟨⟨c,h,p⟩,fields,done_⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨rest,parsed,offset⟩ := inspected s.candidate a (left.get g) paid (Nat.le_refl _) budget selected c h p fields
  unfold CandidateHeader.observe at fields
  obtain ⟨⟨hdr,pos⟩,valid,agree⟩ := Option.bind_eq_some_iff.mp fields
  cases agree
  cases done_
  refine ⟨_,rest,parsed,?_⟩
  rw [metadata]
  exact offset ▸ valid

theorem header_bounds (w : ReleaseDirectory.Wire) (h : Compute.Header) (tail : ReleaseDirectory.Wire)
    (ok : Compute.readHeader w=some (h,tail)) :
    h.banks≤64 ∧ SizedHeader.consumed h=w.length-tail.length := by
  have sizes := congrArg List.length (SizedHeader.tail_eq w h tail ok).1
  simp only [List.length_drop] at sizes
  have valid : h.banks≤64 ∧ 0<tail.length := by
    cases w with
    | nil => contradiction
    | cons byte bs =>
      simp only [Compute.readHeader] at ok
      split at ok
      · contradiction
      · rename_i count
        split at ok
        · split at ok
          · contradiction
          · rename_i left; cases ok
            exact ⟨Nat.le_of_not_lt count,by cases tail <;> simp_all⟩
        · cases digit : Compute.readUleb 4 bs with
          | none => rw [digit] at ok; cases ok
          | some pair =>
            obtain ⟨n,r⟩ := pair
            rw [digit] at ok
            change (if n>Compute.blockLimit || r.isEmpty then none else some _) = _ at ok
            split at ok
            · contradiction
            · rename_i fits; cases ok
              exact ⟨Nat.le_of_not_lt count,by cases r <;> simp_all⟩
  exact ⟨valid.1,by omega⟩

end RegScript.NanoBase.PresentedFrame
