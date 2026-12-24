import RegScript.Nano.Walk.HashOps
import RegScript.Nano.Control.AtomBytes

namespace RegScript.NanoBase.WalkHashOps
open ControlBranch OperandFrame CandidateProbe

theorem forbiddenLegacy (d : ReleaseControl.Directory) (mode : Option Nat) (code args : Bytes) (pc len depth width : Nat) (h k : UInt8)
    (family : h.toNat/16=11) (legacy : k.toNat=13 ∨ k.toNat=15) :
    ProgramTokens.source d mode code pc len depth≠.atom width (.ordinary h (k::args)) := by
  intro decoded
  obtain ⟨_,rest,part⟩ := TapeBytes.ordinaryPrefix _ _ _ _ _ _ _ _ _ decoded
  simp only [ProgramTokens.source,part,List.cons_append,CompiledScan.read_eq,Scanner.frame_eq] at decoded
  have x : h ≠ 0x5c := by intro e; subst h; contradiction
  have direct : h ≠ 0x5e := by intro e; subst h; contradiction
  have y : h ≠ 0x5d := by intro e; subst h; contradiction
  have z : h ≠ 0x53 := by intro e; subst h; contradiction
  rcases legacy with a|a <;> simp [ReleaseControl.frame,x,direct,y,z,ReleaseControl.policyMarker,family,a,ProgramTokens.token] at decoded

theorem row_eq (wire : Nat → Nat → Source n) (f : Frame n) (xs : Bytes) (small : xs.length≤520)
    (input : ∀ pos (h : pos<xs.length) (i : Fin 8),(wire pos i.val).read f=xs[pos].toBitVec.getLsbD i.val) :
    (fun i => (WalkFields.row xs.length wire i).read f)=BankProgram.encodeValue 520 xs := by
  funext j
  by_cases live : j.val=0
  · simp [WalkFields.row,BankProgram.encodeValue,live,small,Source.read]
  by_cases head : j.val≤10
  · simp [WalkFields.row,BankProgram.encodeValue,head,live,Source.read]
  by_cases byte : (j.val-11)/8<xs.length
  · simp only [WalkFields.row,live,head,if_false,byte,if_true,BankProgram.encodeValue,
      List.getElem?_eq_getElem byte,Option.getD_some]
    exact input _ byte ⟨_,by omega⟩
  · simp [WalkFields.row,BankProgram.encodeValue,head,live,byte,Source.read]

/-- A physical SHA operation emits the truncated digest as a canonical
register row and preserves every pin outside its digest and node. -/
theorem hash_eq (w : Layout width m) (size : Nat) (message : Nat → Fin 8 → Source Data)
    (xs : Bytes) (f : Frame m) (fit : size≤32)
    (input : ∀ pos (h:pos<xs.length) (j:Fin 8),(message pos j).read ((data w).get f)=xs[pos].toBitVec.getLsbD j.val) :
    let dst := (data w).inside node
    ∃ g,eval (hash w size xs.length message) f=some g ∧ dst.get g=BankProgram.encodeValue 520 ((Hash.sha256 xs).take size) ∧
      ∀ j, (sha w).localPin j=none → dst.localPin j=none → g j=f j := by
  let dst := (data w).inside node
  have apart := dataBeforeSha w
  obtain ⟨mid,ran,dig,old⟩ := WalkSha.digest_pins (data w) message (sha w) xs f (fun _ _ _ j _ => apart j) input
  have first : eval (.checked (WalkSha.compiledDigest (data w) message xs.length (sha w) apart)) f=some mid := by
    rw [←correct];change run (lower (WalkSha.digest (data w) message xs.length (sha w))) f=_;rw [correct,ran]
  let out := (Hash.sha256 xs).take size
  have length : out.length=size := by
    have known := congrArg List.length dig
    simp only [WalkSha.digestBytes,List.length_ofFn] at known
    simp [out,←known,Nat.min_eq_left fit]
  let pins := fun byte bit => WalkSha.digestPin byte (⟨bit%8,by omega⟩ : Fin 8)
  have row : (fun i => (WalkFields.row size pins i).read ((sha w).get mid))=BankProgram.encodeValue 520 out := by
    rw [←length]
    apply row_eq pins _ out (by omega)
    intro pos inside j
    have bound : pos<32 := by omega
    have atByte : out[pos]=(WalkSha.digestBytes ((sha w).get mid))[pos]'(by simp [WalkSha.digestBytes];omega) := by
      simp only [out,←dig,List.getElem_take]
    simp only [atByte,WalkSha.digestBytes,List.getElem_ofFn,bits_at] <;> simp [pins,Nat.mod_eq_of_lt j.isLt]
  refine ⟨dst.put mid (BankProgram.encodeValue 520 out),?_,Layout.get_put ..,?_⟩
  · change (eval (.checked (WalkSha.compiledDigest (data w) message xs.length (sha w) apart)) f).bind _=_
    rw [first,Option.bind_some]
    change some (dst.put mid (fun i => (WalkFields.row size pins i).read ((sha w).get mid)))=_
    rw [row]
  · intro j outsideSha outsideNode
    change dst.localPin j=none at outsideNode
    simp only [Layout.put,outsideNode];exact old j outsideSha

end RegScript.NanoBase.WalkHashOps
