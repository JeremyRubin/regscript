import RegScript.Nano.Mounted.Scan
import RegScript.Nano.Presented.Layout

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

namespace RegScript.NanoBase.PresentedAdmission
open CandidateProbe DirectoryMachine

/-- All inputs to the pooled debit come from the original presentation,
its selected live program, the directory parser and the supplied ticks. -/
def debit (s : PresentedFrame.Shape) (control : Bytes) (annex : Option Bytes) (length : Nat) (ticks : UInt32) (charge : Nat) :=
  EntryProgram.expected (shape s) (control.headD 0)
    (if 0<s.annex.getD 0 then (annex.getD []).headD 0 else control.headD 0) length ticks.toNat charge

private theorem sourceRan (s : PresentedFrame.Shape) (f : Frame (PresentedFrame.size s)) (buf : Frame (DirectoryMachine.size (PresentedDirectory.capacity s)))
    (g : Frame (PresentedDirectory.size s)) (h : run (PresentedDirectory.body s) (Product.pack f buf)=some g) :
    run (PresentedFrame.body s) f=some ((PresentedDirectory.source s).get g) := by
  rw [PresentedDirectory.body_eq] at h
  obtain ⟨a,ran,next⟩ := Option.bind_eq_some_iff.mp h
  split at next
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp next
    simpa only [PresentedDirectory.source,Product.left_get] using ran
  · contradiction

private theorem sourceArgs (s : PresentedFrame.Shape) (d : Frame (PresentedDirectory.size s)) (ticks : UInt32) :
    let f := Product.pack d (fun j : Fin 32 => ticks.toBitVec.getLsbD j.val)
    let a := (PresentedDirectory.source s).get d
    let st := state (PresentedDirectory.capacity s) ((PresentedDirectory.directory s).get d)
    octet f (ports s).control = octet a (PresentedFrame.controlByte s) ∧
      octet f (ports s).annex = (if h : 0<s.annex.getD 0 then octet a (PresentedFrame.annexPin s ⟨0,h⟩) else octet a (PresentedFrame.controlByte s)) ∧
      (PinnedWord.value (ports s).decoded f).toNat=val st live ∧
      (PinnedWord.value (ports s).ticks f).toNat=ticks.toNat ∧
      (PinnedWord.value (ports s).charge f).toNat=val st charge := by
  dsimp only
  have right_ := Product.right_get d (fun j : Fin 32 => ticks.toBitVec.getLsbD j.val)
  let f := Product.pack d (fun j : Fin 32 => ticks.toBitVec.getLsbD j.val)
  have low (k : Nat) (is : Fin k → Fin (PresentedDirectory.size s)) :
      bits (fun j => f ((Product.left (PresentedDirectory.size s) 32).pin (is j)))=bits (fun j => d (is j)) := by
    simp only [f,Product.pack_left]
  refine ⟨congrArg UInt8.ofBitVec (low _ _),?_,congrArg BitVec.toNat (low _ _),?_,congrArg BitVec.toNat (low _ _)⟩
  · have raw : octet f (ports s).annex = octet ((PresentedDirectory.source s).get d) (fun j =>
        if h : 0<s.annex.getD 0 then PresentedFrame.annexPin s ⟨0,h⟩ j else PresentedFrame.controlByte s j) :=
      congrArg UInt8.ofBitVec (low _ _)
    rw [raw]
    by_cases has : 0<s.annex.getD 0
    · rw [dif_pos has]; apply congrArg (octet _); funext j; exact dif_pos has
    · rw [dif_neg has]; apply congrArg (octet _); funext j; exact dif_neg has
  · apply congrArg BitVec.toNat
    change bits ((Product.right (PresentedDirectory.size s) 32).get f)=ticks.toBitVec
    rw [right_]
    exact BitVec.eq_of_getLsbD_eq fun i hi => bits_at _ ⟨i,hi⟩

private theorem sameDebit (s : EntryProgram.Shape) {a b c d : UInt8} {l m t u x y : Nat}
    (ac : a=c) (bd : b=d) (lm : l=m) (tu : t=u) (xy : x=y) :
    EntryProgram.expected s a b l t x=EntryProgram.expected s c d m u y := by cases ac;cases bd;cases lm;cases tu;cases xy;rfl

private theorem liftReport {x : Option α} {y : Option β} {z : Option γ} (px : α → κ × β) (py : β → κ × β)
    (same : x.map px=y.map py) (P : β → γ → Prop) (Q : α → γ → Prop) (layouts : Option.Rel P y z)
    (step : ∀ a b c, y=some b → px a=py b → P b c → Q a c) : Option.Rel Q x z := by
  cases layouts with
  | none => cases x <;> simp_all
  | some rel =>
    cases x with
    | none => contradiction
    | some a => exact .some (step _ _ _ rfl (Option.some.inj same) rel)

abbrev LayoutResult := ReleaseHost.Envelope × DirectorySpans.Plan × Nat

def source (script stream item control : Bytes) (annex : Option Bytes) : Option LayoutResult := do
  let e ← CompiledEnvelope.frame FourHWire.decode script stream item control annex
  let (p,k) ← DirectoryPosition.parse (e.program.map UInt8.toFin)
  pure (e,p,k)

attribute [local irreducible] size DirectoryMachine.size PresentedDirectory.capacity CandidateFrame.size

/-- Running admission on the original witness determines the directory,
decoded byte count and exact 65-bit debit, including an unfunded debit. -/
theorem source_layout (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    let s := PresentedFrame.shape script stream item control annex
    Option.Rel (fun a (r : LayoutResult) =>
      bits ((receipt s).get a)=debit s control annex r.1.program.length ticks r.2.2 ∧
      PresentedFrame.observe s ((authenticated s).get a)=some r.1 ∧
      Reports (r.1.program.map UInt8.toFin) r.2.1.header (MountedScan.registers s a) r.2)
      (run (body s) (input script stream item control annex ticks)) (source script stream item control annex) := by
  let s := PresentedFrame.shape script stream item control annex
  let auth := PresentedFrame.input script stream item control annex
  let d := Product.pack auth (fun _ : Fin (DirectoryMachine.size (PresentedDirectory.capacity s)) => false)
  have layouts := PresentedDirectory.input_layout script stream item control annex (fun _ => false)
  have maps := directory_eq s d ticks
  unfold source
  rw [←PresentedFrame.frame_eq]
  apply liftReport _ _ maps _ _ layouts
  intro a out r ran equal info
  have sourceRan_ := sourceRan s auth _ out ran
  have marks := PresentedFrame.channels _ _ _ _ _ _ sourceRan_
  have h := sourceArgs s out ticks
  have backingEq := congrArg Prod.snd equal
  change (backing s).get a=out at backingEq
  have authEq := congrArg (PresentedDirectory.source s).get backingEq
  have dirEq := congrArg (fun u => state (PresentedDirectory.capacity s) ((PresentedDirectory.directory s).get u)) backingEq
  refine ⟨?_,?_,?_⟩
  case refine_2 =>
    change PresentedFrame.observe s ((PresentedDirectory.source s).get ((backing s).get a))=some r.1
    rw [authEq];exact info.1
  case refine_3 =>
    change Reports _ _ (state (PresentedDirectory.capacity s) ((PresentedDirectory.directory s).get ((backing s).get a))) _
    rw [dirEq];exact info.2
  have recorded := congrArg Prod.fst equal
  change bits ((receipt s).get a)=EntryProgram.expected _ _ _ _ _ _ at recorded
  have len : r.1.program.length=val (state _ ((PresentedDirectory.directory s).get out)) live := by simpa using info.2.input.size
  apply recorded.trans
  apply sameDebit _ (h.1.trans marks.1) _ (h.2.2.1.trans len.symm) h.2.2.2.1 (h.2.2.2.2.trans info.2.cost.symm)
  apply h.2.1.trans
  by_cases has : 0<s.annex.getD 0
  · rw [dif_pos has,if_pos has]
    exact (marks.2 ⟨0,has⟩).trans (by cases annex.getD [] <;> rfl)
  · rw [dif_neg has,if_neg has];exact marks.1

end RegScript.NanoBase.PresentedAdmission
