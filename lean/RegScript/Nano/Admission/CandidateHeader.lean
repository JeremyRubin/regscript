import RegScript.Nano.Admission.CandidateFrame
import RegScript.Nano.Admission.HeaderPorts

namespace RegScript.NanoBase.CandidateHeader
open CandidateFrame CandidateProbe

private def ports (s : Shape) : HeaderPorts.Ports (CandidateFrame.size s) where
  length i := lengthPin s ⟨i.val,by have := i.isLt; omega⟩
  bytes i := bytePin s ⟨i.val,by have := i.isLt; unfold Auth.DecodedFrame.maximum; omega⟩

private def work := (Circuit.wordProgram HeaderPorts.expression).size
def size (s : Shape) := CandidateFrame.size s + work + 69
def src (s : Shape) : Layout (CandidateFrame.size s) (size s) := Layout.slice 0 (by unfold size; omega)
private def scratch (s : Shape) : Layout work (size s) := Layout.slice (CandidateFrame.size s) (by unfold size; omega)
def out (s : Shape) : Layout 69 (size s) := Layout.slice (CandidateFrame.size s+work) (Nat.le_refl _)

def body (s : Shape) : Body (size s) :=
  .seq ((src s).link (CandidateFrame.body s))
    (HeaderPorts.body (ports s) (src s) (scratch s) (out s))

def observe (s : Shape) (f : Frame (size s)) := do
  let (hdr,offset) ← HeaderPorts.observe (out s) f
  return (selected s ((src s).get f),hdr,offset)

def result (chosen : Candidate.Selected) := do
  let (hdr,_) ← Compute.readHeader (chosen.program.map UInt8.toFin)
  return (chosen,hdr,SizedHeader.consumed hdr)

private theorem sourcePins (s : Shape) (f : Frame (CandidateFrame.size s))
    (fit : (selected s f).program.length < 2^32) :
    (bits fun i => f ((ports s).length i)).toNat = (selected s f).program.length ∧
    ∀ i : Fin 6, ∀ hi : i.val < (selected s f).program.length,
      octet f ((ports s).bytes i) = (selected s f).program[i.val] := by
  constructor
  · have same : bits (fun i => f ((ports s).length i)) = BitVec.ofNat 32 (selected s f).program.length := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [bits_at _ ⟨i,hi⟩]
      exact (length_bit s f ⟨i,by omega⟩).trans (by rw [BitVec.getLsbD_ofNat]; simp [hi])
    rw [same,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · intro i hi
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [octet_at _ _ ⟨j,hj⟩]
    simpa only [ports,getElem!_pos (selected s f).program i.val hi] using byte_bit s f ⟨i.val,by have := i.isLt; unfold Auth.DecodedFrame.maximum; omega⟩ ⟨j,hj⟩ hi

private theorem chosen_fits (s : Shape) (f : Frame (CandidateFrame.size s)) (paid : Nat)
    (valid : s.item ≤ paid ∧ paid ≤ Auth.DecodedFrame.maximum) (c : Candidate.Selected)
    (ok : Candidate.spec (programInput s f) (pathInput s f) (scriptInput s f)
      (FourHWire.decode ⟨(programInput s f).toArray⟩ paid) = some c) : c.program.length < 2^32 := by
  unfold Candidate.spec at ok
  split at ok
  · cases ok
    have size : (programInput s f).length=s.item := by
      change ((CandidatePorts.raw s).map _).length = _
      simp
    rw [size]; unfold Auth.DecodedFrame.maximum at valid; omega
  · cases dec : FourHWire.decode ⟨(programInput s f).toArray⟩ paid with
    | none => simp [dec] at ok
    | some bs =>
      have fits := (FourHWire.decode_bounds dec).2.2.2.1
      simp only [dec,bind,Option.bind_some] at ok
      by_cases yes : CompiledMerkle.committed bs (pathInput s f) (scriptInput s f)
      · simp [yes,guard,pure] at ok
        cases ok; change bs.length < 2^32; omega
      · simp [yes,guard,failure] at ok

private theorem disjointSlices {n m a b total : Nat} (ha : a+n ≤ total) (hb : b+m ≤ total)
    (sep : a+n ≤ b ∨ b+m ≤ a) (i : Fin m) :
    (Layout.slice a ha).localPin ((Layout.slice b hb).pin i) = none := by
  have := i.isLt
  simp [Layout.slice]; omega

private theorem within {v : α} {x : Option α} {b : Prop} [Decidable b]
    (h : some v = if b then x else none) : b ∧ x = some v := by
  by_cases hb : b
  · rw [if_pos hb] at h; exact ⟨hb,h.symm⟩
  · rw [if_neg hb] at h; contradiction

private theorem result_eq (c : Candidate.Selected) (metadata : Option (Compute.Header × Nat))
    (info : metadata = ((Compute.readHeader (c.program.map UInt8.toFin)).map Prod.fst).map
      (fun h => (h,SizedHeader.consumed h))) :
    (metadata.bind fun (h,pos) => some (c,h,pos)) = result c := by
  rw [info]
  unfold result
  cases Compute.readHeader (c.program.map UInt8.toFin) with
  | none => rfl
  | some pair => obtain ⟨hdr,tail⟩ := pair; rfl

attribute [local irreducible] CandidateFrame.size CandidateFrame.selected CandidateFrame.body
  HeaderPorts.body HeaderPorts.expression CandidatePorts.args Auth.DecodedFrame.size

private theorem layer (s : Shape) (f : Frame (size s)) (g : Frame (CandidateFrame.size s))
    (live : (selected s g).program.length < 2^32) :
    (run (HeaderPorts.body (ports s) (src s) (scratch s) (out s)) ((src s).put f g)).bind (observe s) =
      result (selected s g) := by
  let hdr := HeaderPorts.body (ports s) (src s) (scratch s) (out s)
  let intermediate := (src s).put f g
  have entered : (src s).get intermediate = g := (src s).get_put f g
  obtain ⟨len,first⟩ := sourcePins s g live
  have sep (i : Fin (CandidateFrame.size s)) : (scratch s).localPin ((src s).pin i) = none := by
    exact disjointSlices _ _ (Or.inr (by omega)) i
  have top (i : Fin work) : (out s).localPin ((scratch s).pin i) = none := by
    exact disjointSlices _ _ (Or.inr (Nat.le_refl _)) i
  obtain ⟨next,hr,info,rest⟩ := HeaderPorts.selected (ports s) (src s) (scratch s) (out s)
    intermediate (selected s g).program sep top (by rwa [entered]) (by rwa [entered])
  have kept : (src s).get next = g := by
    funext i
    have same := rest ((src s).pin i) (disjointSlices _ _ (Or.inr (by omega)) i) (sep i)
    exact same.trans (congrFun entered i)
  change (run hdr intermediate).bind (observe s) = result (selected s g)
  change run hdr intermediate = some next at hr
  rw [hr,Option.bind_some]
  change (HeaderPorts.observe (out s) next).bind
    (fun (h,pos) => some (selected s ((src s).get next),h,pos)) = _
  rw [kept]
  exact result_eq (selected s g) _ info

private theorem afterRun (first : Option α) (put : α → β) (second : β → Option β) (read : β → Option γ)
    (select : α → δ) (publish : δ → Option γ)
    (step : ∀ g, first = some g → (second (put g)).bind read = publish (select g)) :
    ((first.map put).bind second).bind read = (first.map select).bind publish := by
  cases first with
  | none => rfl
  | some v => exact step v rfl

theorem body_eq (s : Shape) (f : Frame (size s)) (paid : Nat) (bound : paid ≤ s.witnessLimit)
    (budget : amount s ((src s).get f) = min paid 4000001) :
    (run (body s) f).bind (observe s) =
      ((run (CandidateFrame.body s) ((src s).get f)).map (selected s)).bind result := by
  let input := (src s).get f
  have auth := CandidateFrame.body_eq s input paid bound budget
  rw [body,run,Layout.link_eq]
  apply afterRun
  intro g ran
  have good : some (selected s g) = _ := (congrArg (Option.map (selected s)) ran).symm.trans auth
  obtain ⟨ok,h⟩ := within good
  exact layer s f g (chosen_fits s input paid ok (selected s g) h)

end RegScript.NanoBase.CandidateHeader
