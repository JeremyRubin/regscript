import RegScript.NanoDirectoryView
import RegScript.NanoOriginalAdmission

namespace RegScript.NanoBase.PresentedScan
open CandidateProbe DirectoryMachine

set_option maxRecDepth 8192
attribute [local irreducible] PresentedAdmission.size DirectoryMachine.size PresentedDirectory.capacity CandidateFrame.size

private abbrev Reader (n : Nat) := Fin n → Option Bool
private abbrev Agrees (f : Frame n) (read : Reader n) := ∀ j b, read j=some b → f j=b

private def field (l : Layout k n) (r : Reader k) : Reader n := fun j => (l.localPin j).bind r
private theorem field_ok (l : Layout k n) (r : Reader k) (f : Frame n) (v : Agrees (l.get f) r) : Agrees f (field l r) := by
  intro j b h
  obtain ⟨k,located,val⟩ := Option.bind_eq_some_iff.mp h
  exact (congrArg f (l.pin_read j k located).symm).trans (v k b val)

private def both (r s : Reader n) : Reader n := fun j => (r j).orElse (fun _ => s j)
private theorem both_ok {r s : Reader n} {f : Frame n} (a : Agrees f r) (b : Agrees f s) : Agrees f (both r s) := by
  intro j v got
  unfold both at got
  cases x : r j with
  | none => rw [x] at got;exact b _ _ got
  | some w => rw [x] at got;exact a _ _ (x.trans got)

private def bytesAt (n : Nat) (port : Fin n → Fin 8 → Fin m) (value : Fin n → UInt8) : Reader m := fun j => do
  if first : 0<n then
    let delta := j.val-(port ⟨0,first⟩ 0).val
    if bound : delta/8<n then
      let i : Fin n := ⟨delta/8,bound⟩
      let bit : Fin 8 := ⟨delta%8,Nat.mod_lt _ (by decide)⟩
      guard (port i bit=j)
      return (value i).toBitVec.getLsbD bit.val
    else none
  else none

private theorem bytesAt_ok (port : Fin n → Fin 8 → Fin m) (value : Fin n → UInt8) (f : Frame m)
    (ok : ∀ i k, f (port i k)=(value i).toBitVec.getLsbD k.val) : Agrees f (bytesAt n port value) := by
  intro j b hit
  unfold bytesAt at hit
  split at hit <;> try contradiction
  dsimp only at hit
  split at hit <;> try contradiction
  simp only [guard,bind] at hit
  split at hit <;> try contradiction
  rename_i eq
  cases hit
  exact (congrArg f eq.symm).trans (ok _ _)

private def witnessed (s : PresentedFrame.Shape) (e : ReleaseHost.Envelope) : Reader (PresentedFrame.size s) :=
  both (bytesAt _ (PresentedFrame.streamPin s) (fun i => e.stream[i.val]?.getD 0))
    (both (bytesAt _ (PresentedFrame.leafPin s) (fun i => e.leaf[i.val]!))
      (bytesAt _ (PresentedFrame.annexPin s) (fun i => (e.annex.getD [])[i.val]?.getD 0)))

private theorem witnessed_ok (s : PresentedFrame.Shape) (e : ReleaseHost.Envelope) (f : Frame (PresentedFrame.size s))
    (selected : PresentedFrame.observe s f=some e) : Agrees f (witnessed s e) := by
  apply both_ok _ (both_ok (bytesAt_ok _ _ _ (PresentedFrame.leaf_bit s f e selected)) _)
  · apply bytesAt_ok
    intro i j
    rw [←PresentedFrame.stream_eq s f e selected,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
    exact (octet_at _ _ j).symm
  · apply bytesAt_ok
    intro i j
    have source := PresentedFrame.annex_eq s f e selected
    by_cases present : s.annex.isSome
    · simp only [present,if_true] at source
      rw [←source,Option.getD_some,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
      exact (octet_at _ _ j).symm
    · have no := Option.not_isSome_iff_eq_none.mp present
      have absent : s.annex.getD 0=0 := by rw [no];rfl
      have impossible := i.isLt;omega

private def packed (v : PooledEntry.Receipt) : BitVec 65 := 1#1 ++ (v.spent.toBitVec ++ v.remaining.toBitVec)

private theorem packed_eq (v : BitVec 65) (paid : PooledEntry.Receipt) (ok : EntryProgram.unpack v=some paid) : packed paid=v := by
  unfold EntryProgram.unpack at ok
  split at ok <;> try contradiction
  rename_i flag
  cases ok
  change (1#1 ++ (v.extractLsb' 32 32 ++ v.extractLsb' 0 32))=v
  bv_decide

/-- Physical data used after admission consists of the public debit, the
selected program and directory, and the original authenticated channels. -/
def livePins (s : PresentedFrame.Shape) (v : Funded) : Reader (size s) :=
  let r := v.layout
  let cost := field (receipt s) (fun i => some ((packed v.paid).getLsbD i.val))
  let program := field (PresentedScan.program s) (readPin (cap s) r.1.program r.2.1 r.2.2)
  both cost (both program (field (authenticated s) (witnessed s r.1)))

theorem livePins_ok (s : PresentedFrame.Shape) (v : Funded) (g : Frame (size s)) (rep : FundedRep s g v) :
    Agrees g (livePins s v) := by
  let r := v.layout
  have d : Agrees ((program s).get g) (readPin (cap s) r.1.program r.2.1 r.2.2) :=
    readPin_eq r.1.program r.2.1 r.2.2 ((program s).get g) rep.2.2
  have a := witnessed_ok s r.1 ((authenticated s).get g) rep.2.1
  exact both_ok (f:=g) (by
    apply field_ok
    intro i b hit
    cases hit
    have pub := packed_eq _ _ rep.1
    exact (bits_at ((receipt s).get g) i).symm.trans (congrArg (fun v => v.getLsbD i.val) pub.symm))
    (both_ok (field_ok (program s) _ g d) (field_ok (authenticated s) _ g a))

end RegScript.NanoBase.PresentedScan
