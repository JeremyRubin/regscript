import RegScript.Nano.Presented.Directory
import RegScript.Nano.Program.PortProgram
import RegScript.Nano.Admission.EntryReceipt

namespace RegScript.NanoBase.PresentedAdmission
open Std.Tactic.BVDecide PortProgram CandidateProbe

structure Ports (n : Nat) where
  control : Fin 8 → Fin n
  annex : Fin 8 → Fin n
  decoded : Fin 32 → Fin n
  ticks : Fin 32 → Fin n
  charge : Fin 32 → Fin n

private def tree (p : Ports n) : Lean.RArray (Port n) :=
  .branch 2 (.branch 1 (.leaf ⟨8,p.control⟩) (.leaf ⟨8,p.annex⟩))
    (.branch 3 (.leaf ⟨32,p.decoded⟩) (.branch 4 (.leaf ⟨32,p.ticks⟩) (.leaf ⟨32,p.charge⟩)))

private abbrev expr := EntryProgram.fundedExpression
private def cost (s : EntryProgram.Shape) (p : Ports n) (f : Frame n) :=
  EntryProgram.expected s (octet f p.control) (octet f p.annex) (PinnedWord.value p.decoded f).toNat
    (PinnedWord.value p.ticks f).toNat (PinnedWord.value p.charge f).toNat

private theorem expr_eq (s : EntryProgram.Shape) (p : Ports n) (f : Frame n) :
    (expr s).eval (assign f (tree p)) = cost s p f := by
  rw [expr,EntryProgram.fundedExpression,EntryProgram.result_eq]; rfl

private def kernel (shape : EntryProgram.Shape) (p : Ports n) (input : Layout n frame)
    (work : Layout (Circuit.wordProgram (expr shape)).size frame) (output : Layout 65 frame) : Body frame :=
  (Circuit.wordProgram (expr shape)).call input work output (wire (tree p))

theorem kernel_eq (shape : EntryProgram.Shape) (p : Ports n) (input : Layout n frame)
    (work : Layout (Circuit.wordProgram (expr shape)).size frame) (output : Layout 65 frame)
    (f : Frame frame) (separate : ∀ i, work.localPin (input.pin i) = none)
    (off : ∀ i, output.localPin (work.pin i) = none) :
    ∃ g, run (kernel shape p input work output) f = some g ∧ bits (output.get g) = cost shape p (input.get f) ∧
      ∀ j, output.localPin j = none → work.localPin j = none → g j = f j := by
  obtain ⟨g,done_,value,keep⟩ := Circuit.call_eq (expr shape) input work output (wire (tree p)) f
    (assign (input.get f) (tree p)) separate off (wire_eq _ _)
  refine ⟨g,done_,?_,keep⟩
  rw [←expr_eq]
  exact BitVec.eq_of_getLsbD_eq fun i hi => (bits_at (output.get g) ⟨i,hi⟩).trans (value ⟨i,hi⟩)

/-- After authentication, the control consists of its marker and the
exact sibling bytes. The transmitted item and stream retain their own extents. -/
def shape (s : PresentedFrame.Shape) : EntryProgram.Shape := ⟨s.stream,s.candidate.item,s.candidate.siblings+1,s.annex⟩
private def nArgs (s : PresentedFrame.Shape) := PresentedDirectory.size s+32
private def work (s : PresentedFrame.Shape) := (Circuit.wordProgram (expr (shape s))).size
private def cachedWork (s : PresentedFrame.Shape) := s.admissionSize.get

@[csimp] private theorem work_cached : work=cachedWork := by
  funext s;exact s.admissionSize_eq.symm

def size (s : PresentedFrame.Shape) := nArgs s + work s +65
private def args (s : PresentedFrame.Shape) : Layout (nArgs s) (size s) := .slice 0 (by unfold size; omega)
private def scratch (s : PresentedFrame.Shape) : Layout (work s) (size s) := .slice (nArgs s) (by unfold size; omega)
def receipt (s : PresentedFrame.Shape) : Layout 65 (size s) := .slice (nArgs s+work s) (Nat.le_refl _)
private def before (s : PresentedFrame.Shape) := Product.left (PresentedDirectory.size s) 32
private def budget (s : PresentedFrame.Shape) := Product.right (PresentedDirectory.size s) 32

def directory (s : PresentedFrame.Shape) :=
  ((args s).inside (before s)).inside (PresentedDirectory.directory s)

def authenticated (s : PresentedFrame.Shape) :=
  ((args s).inside (before s)).inside (PresentedDirectory.source s)

def backing (s : PresentedFrame.Shape) := (args s).inside (before s)

def fromDirectory (s : PresentedFrame.Shape) (d : Frame (PresentedDirectory.size s)) (ticks : UInt32) :=
  (args s).put (fun _ => false) (Product.pack d (fun j => ticks.toBitVec.getLsbD j.val))

def fromFrame (s : PresentedFrame.Shape) (auth : Frame (PresentedFrame.size s)) (ticks : UInt32) :=
  fromDirectory s (Product.pack auth (fun _ => false)) ticks

def input (script stream item control : List UInt8) (annex : Option (List UInt8)) (ticks : UInt32) :=
  fromFrame _ (PresentedFrame.input script stream item control annex) ticks

private def marker (s : PresentedFrame.Shape) (i : Fin 8) : Fin (PresentedFrame.size s) :=
  (Product.right (CandidateHeader.size s.candidate) (PresentedFrame.rows s*8)).pin
    (Compile.wire (⟨0,by unfold PresentedFrame.rows; omega⟩ : Fin (PresentedFrame.rows s)) i)

def ports (s : PresentedFrame.Shape) : Ports (nArgs s) :=
  let auth := (before s).inside (PresentedDirectory.source s)
  let dir := (before s).inside (PresentedDirectory.directory s)
  let reg := fun r => (dir.inside (DirectoryMachine.words (PresentedDirectory.capacity s) r)).pin
  {control := fun i => auth.pin (marker s i)
   annex := fun i => auth.pin (if h : 0<s.annex.getD 0 then PresentedFrame.annexPin s ⟨0,h⟩ i else marker s i)
   decoded := reg DirectoryMachine.live, ticks := (budget s).pin, charge := reg DirectoryMachine.charge}

/-- Raw witness authentication, directory parsing and pooled admission
execute in order. The public receipt and all program and directory pins
remain available to the main and routine scans. -/
def body (s : PresentedFrame.Shape) : Body (size s) :=
  .seq (((args s).inside (before s)).link (PresentedDirectory.body s))
    (kernel (shape s) (ports s) (args s) (scratch s) (receipt s))

private theorem outside {m n a b w : Nat} (lhs : a+m≤w) (rhs : b+n≤w)
    (away : a+m≤b ∨ b+n≤a) (i : Fin n) :
    (Layout.slice a lhs).localPin ((Layout.slice b rhs).pin i) = none := by
  have := i.isLt; simp [Layout.slice]; omega

private theorem follow (host : Layout k frame) (first : Body k) (second : Body frame)
    (input : Layout n frame) (out : Layout 65 frame) (answer : Frame n → BitVec 65)
    (step : ∀ f, ∃ g, run second f=some g ∧ bits (out.get g)=answer (input.get f) ∧ input.get g=input.get f)
    (f : Frame frame) :
    (run (.seq (host.link first) second) f).map (fun g => (bits (out.get g),input.get g)) =
      (run first (host.get f)).map fun g => let original := input.get (host.put f g)
        (answer original,original) := by
  rw [run,Layout.link_eq]
  cases start : run first (host.get f) with
  | none => rfl
  | some h =>
    obtain ⟨g,ran,result,keep⟩ := step (host.put f h)
    rw [Option.map_some,Option.bind_some,ran,Option.map_some,Option.map_some,result,keep]

/-- The entry receipt consumes the exact on-frame directory charge and
decoded size. The original authenticated fields survive the debit. -/
theorem body_eq (s : PresentedFrame.Shape) (f : Frame (size s)) :
    let host := (args s).inside (before s)
    (run (body s) f).map (fun g => (bits ((receipt s).get g),(args s).get g)) =
      (run (PresentedDirectory.body s) (host.get f)).map fun g =>
        let input := (args s).get (host.put f g)
        (cost (shape s) (ports s) input,input) := by
  let host := (args s).inside (before s)
  let separate (i : Fin (nArgs s)) : (scratch s).localPin ((args s).pin i) = none :=
    outside _ _ (Or.inr (by omega)) i
  let off (i : Fin (work s)) : (receipt s).localPin ((scratch s).pin i) = none :=
    outside _ _ (Or.inr (Nat.le_refl _)) i
  apply follow host (PresentedDirectory.body s) _ (args s) (receipt s) (cost (shape s) (ports s))
  intro mid
  obtain ⟨r,ran,output,kept⟩ := kernel_eq (shape s) (ports s) (args s) (scratch s) (receipt s) mid separate off
  refine ⟨r,ran,output,?_⟩
  funext i
  exact kept _ (outside _ _ (Or.inr (by omega)) i) (separate i)

private theorem projectDirectory (src : Layout (v+k) m) (out : Layout 65 m) (program : Body m)
    (first : Body v) (costOf : Frame (v+k) → BitVec 65) (d : Frame v) (t : Frame k) (base : Frame m)
    (fact : let f := src.put base (Product.pack d t)
      let host := src.inside (Product.left v k)
      (run program f).map (fun g => (bits (out.get g),src.get g)) =
        (run first (host.get f)).map (fun g => let data := src.get (host.put f g); (costOf data,data))) :
    (run program (src.put base (Product.pack d t))).map (fun g => (bits (out.get g),(src.inside (Product.left v k)).get g)) =
      (run first d).map (fun g => (costOf (Product.pack g t),g)) := by
  let extract := fun q : BitVec 65 × Frame (v+k) => (q.1,(Product.left v k).get q.2)
  have projected := congrArg (Option.map extract) fact
  simpa only [extract,Option.map_map,Function.comp_def,Layout.inside_get,Layout.inside_put,
    Layout.get_put,Product.left_get,Product.left_put] using projected

/-- Directory installation changes only its own part of the original
arguments. The debit reads that new directory and the original budget. -/
theorem directory_eq (s : PresentedFrame.Shape) (d : Frame (PresentedDirectory.size s)) (ticks : UInt32) :
    (run (body s) (fromDirectory s d ticks)).map (fun g => (bits ((receipt s).get g),(backing s).get g)) =
      (run (PresentedDirectory.body s) d).map fun g =>
        (cost (shape s) (ports s) (Product.pack g (fun j => ticks.toBitVec.getLsbD j.val)),g) := by
  exact projectDirectory (args s) (receipt s) (body s) (PresentedDirectory.body s)
    (cost (shape s) (ports s)) d _ _ (body_eq s (fromDirectory s d ticks))

end RegScript.NanoBase.PresentedAdmission
