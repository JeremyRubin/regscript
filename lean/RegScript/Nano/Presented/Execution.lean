import RegScript.Nano.Fresh.Evaluation
import RegScript.Nano.Fresh.Array
import RegScript.Nano.Fresh.Outside
import RegScript.Nano.Presented.Walk
import RegScript.Nano.Receipt.ReceiptStage
import RegScript.Nano.Walk.Payload
import RegScript.Nano.Walk.HashOps
import RegScript.Nano.Walk.Reduction

namespace RegScript.NanoBase.PresentedExecution
open OperandFrame CandidateProbe PooledEntry

abbrev fieldWork := WalkFields.width+WalkReduction.width
private abbrev active := max (max fieldWork WalkHashOps.width) ProductALU.width
private abbrev shared := max FreshBank.count active
abbrev workspace (extra : Nat) := shared+extra
abbrev Machine (s : PresentedFrame.Shape) (cells extra : Nat) := PresentedWalk.size s 64 cells (workspace extra)
abbrev Size (s : PresentedFrame.Shape) (cells extra : Nat) := FinalReceipt.Size (Machine s cells extra)

def extension (s : PresentedFrame.Shape) (cells extra : Nat) :=
  (PresentedWalk.extension s 64 cells (workspace extra)).inside (Product.right shared extra)

def descriptors (s : PresentedFrame.Shape) : FreshBank.Ports (PresentedScan.size s) :=
  let word := fun r => ((PresentedScan.program s).inside (DirectoryMachine.words (PresentedDirectory.capacity s) r)).pin
  ⟨word DirectoryMachine.banks,fun i => word (DirectoryMachine.bankRow i 1),
    fun i => word (DirectoryMachine.bankRow i 2),fun i => word (DirectoryMachine.bankRow i 3)⟩

private def baseStep (s : PresentedFrame.Shape) (cells extra : Nat) : ControlBranch.Checked (Machine s cells extra) :=
  let w := workspace extra
  let ext := PresentedWalk.extension s 64 cells w
  let local_ := (Product.left shared extra).inside (Layout.slice 0 (by exact Nat.zero_add _ ▸ Nat.le_max_left FreshBank.count active) : Layout FreshBank.count shared)
  let scratch := ext.inside local_
  let src := PresentedWalk.scanned s 64 cells w
  let store := PresentedWalk.store s 64 cells w
  let away : before src scratch := outside_embedding ext local_ src (PresentedWalk.scanned_extension s 64 cells w)
  let free : before scratch store := before_symm _ _ (outside_embedding ext local_ store (before_symm _ _ (PresentedWalk.extension_store s 64 cells w)))
  let outside_ := PresentedWalk.scanned_store s 64 cells w
  let table := FreshBank.table cells src store scratch away free outside_
  ⟨fun _ => FreshBank.start (descriptors s) cells src store scratch away free outside_,
   FreshBank.startResult (descriptors s) table cells store,
   fun f => (FreshBank.startFrame_eq (descriptors s) cells src store scratch away free outside_ f).trans
     (FreshBank.startResult_eq ..).symm,none,by simp⟩

private def freshStep (s : PresentedFrame.Shape) (cells extra : Nat) : ControlBranch.Checked (Machine s cells extra) :=
  let base := baseStep s cells extra
  let filled := FreshBank.fillArrays (PresentedWalk.store s 64 cells (workspace extra))
  ⟨fun _ => (base.body ()).seq (ControlBranch.lower filled),
    fun f => (base.evaluate f).bind (ControlBranch.eval filled),
    fun f => by rw [run,base.correct];exact congrArg _ (funext (ControlBranch.correct filled)),none,by simp⟩

def fresh (s : PresentedFrame.Shape) (cells extra : Nat) : Body (Machine s cells extra) :=
  (freshStep s cells extra).body ()

attribute [local irreducible] FreshBank.initializedRow FreshBank.fillArrays

set_option maxHeartbeats 800000 in
theorem fresh_eq (s : PresentedFrame.Shape) (cells extra : Nat) (f : Frame (Machine s cells extra)) :
    let sc := PresentedWalk.scanned s 64 cells (workspace extra)
    let st := PresentedWalk.store s 64 cells (workspace extra)
    let machine := StoreFrame.store 64 cells
    ∃ g, run (fresh s cells extra) f=some g ∧ sc.get g=sc.get f ∧
      (∀ i, CandidateProbe.bits ((StoreFrame.bankConfig i cells).get (st.get g))=FreshBank.expected (descriptors s) i (sc.get f)) ∧
      (∀ i, (machine.register i).get (st.get g)=BankProgram.encodeValue 520 []) ∧
      (∀ id j, let slot := (machine.bank id).slots j
        slot.get (st.get g)=FreshBank.initializedRow ((StoreFrame.bankConfig id cells).get (st.get g)) j (slot.get (st.get f))) := by
  intro sc st machine
  obtain ⟨h,base,source,configs,regs,old⟩ := FreshBank.start_eq (descriptors s) cells sc st _ f _ _ _
  obtain ⟨g,done_,headers,rows,rest⟩ := FreshBank.fillArrays_eq st h
  refine ⟨g,?_,?_⟩
  · change ((run ((baseStep s cells extra).body ()) f).bind (run (ControlBranch.lower (FreshBank.fillArrays st))))=some g
    rw [show run ((baseStep s cells extra).body ()) f=some h from base,Option.bind_some,ControlBranch.correct,done_]
  · exact FreshBank.filledViews (descriptors s) sc st f h g source configs regs old headers rows rest
      (PresentedWalk.scanned_store s 64 cells (workspace extra))

theorem fresh_extension (s : PresentedFrame.Shape) (cells extra : Nat) (f g : Frame (Machine s cells extra))
    (ran : run (fresh s cells extra) f=some g) :
    (extension s cells extra).get g=(extension s cells extra).get f := by
  let ext := PresentedWalk.extension s 64 cells (workspace extra)
  let data := Product.left shared extra
  let saved := Product.right shared extra
  let local_ := data.inside (Layout.slice 0 (by exact Nat.zero_add _ ▸ Nat.le_max_left FreshBank.count active) : Layout FreshBank.count shared)
  have separate : before saved data := before_symm _ _ (by
    intro i; simp [saved,data,Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt])
  have readOnly : before (extension s cells extra) (ext.inside local_) :=
    embedding_before ext _ _ (outside_embedding data _ saved separate)
  have bank := PresentedWalk.extension_store s 64 cells (workspace extra)
  let st := PresentedWalk.store s 64 cells (workspace extra)
  change (run ((baseStep s cells extra).body ()) f).bind (run (ControlBranch.lower (FreshBank.fillArrays st)))=some g at ran
  obtain ⟨h,base,done_⟩ := Option.bind_eq_some_iff.mp ran
  rw [ControlBranch.correct] at done_
  obtain ⟨u,actual,_,_,rest⟩ := FreshBank.fillArrays_eq st h
  have same := Option.some.inj (actual.symm.trans done_)
  subst u
  have previous := FreshBank.start_keep (descriptors s) cells _ st _ _ _ _ (extension s cells extra)
    (fun i => bank (saved.pin i)) readOnly f h base
  refine Eq.trans ?_ previous
  funext i
  exact rest _ (fun id j => outside_embedding st _ (extension s cells extra) (fun k => bank (saved.pin k)) i)


private def streamWire (s : PresentedFrame.Shape) (pc : Nat) (i : Fin 8) :=
  if h : pc<s.stream then (PresentedScan.authenticated s).pin (PresentedFrame.streamPin s ⟨pc,h⟩ i)
  else (PresentedScan.receipt s).pin 64

private def live (s : PresentedFrame.Shape) (cells extra : Nat) :=
  let w := workspace extra
  ((PresentedWalk.extension s 64 cells w).inside (Product.left shared extra)).inside
    (Layout.slice 0 (by simpa only [Nat.zero_add] using Nat.le_max_right FreshBank.count active) : Layout active shared)

def productArea (s : PresentedFrame.Shape) (cells extra : Nat) :=
  (live s cells extra).inside (Layout.slice 0 (by
    simpa only [Nat.zero_add] using Nat.le_max_right (max fieldWork WalkHashOps.width) ProductALU.width) : Layout ProductALU.width active)

def numbers (s : PresentedFrame.Shape) (cells extra : Nat) :=
  (live s cells extra).inside (Layout.slice 0 (by simpa only [Nat.zero_add] using Nat.le_trans (Nat.le_max_left fieldWork WalkHashOps.width) (Nat.le_max_left _ ProductALU.width)) : Layout fieldWork active)

def fieldArea (s : PresentedFrame.Shape) (cells extra : Nat) :=
  (numbers s cells extra).inside (Product.left WalkFields.width WalkReduction.width)

def reductionArea (s : PresentedFrame.Shape) (cells extra : Nat) :=
  (numbers s cells extra).inside (Product.right WalkFields.width WalkReduction.width)

def ports (s : PresentedFrame.Shape) (cells extra : Nat) : WalkPayload.Ports (PresentedScan.size s) (Machine s cells extra) 64 cells :=
  let w := workspace extra
  let fields := fieldArea s cells extra
  let scratch := fields.inside (Product.right (Width+Width) Width)
  let store := PresentedWalk.store s 64 cells w
  let fee := PresentedWalk.fee s 64 cells w
  ⟨PresentedWalk.scanned s 64 cells w,PresentedWalk.wire s,
    streamWire s,s.stream,PresentedWalk.streamPosition s 64 cells w,store,scratch,fee⟩

def hashWork (s : PresentedFrame.Shape) (cells extra : Nat) :=
  (live s cells extra).inside (Layout.slice 0 (by simpa only [Nat.zero_add] using Nat.le_trans (Nat.le_max_right fieldWork WalkHashOps.width) (Nat.le_max_left _ ProductALU.width)) : Layout WalkHashOps.width active)

def handlers (s : PresentedFrame.Shape) (cells extra : Nat) (arms : TapeWalk.Handlers (Machine s cells extra)) :=
  let w := workspace extra
  let fields := fieldArea s cells extra
  let sum := reductionArea s cells extra
  let hashing := hashWork s cells extra
  let p := ports s cells extra
  let next := WalkPayload.plan p (by decide) arms.ordinary
  let next := fun (h : UInt8) pc len => if h.toNat/16=10 then
    WalkReduction.plan (fun n j => p.source.pin (p.code n j)) p.store fields sum (by decide) p.fee h pc len else next h pc len
  let length := fun i => p.source.pin ((PresentedScan.authenticated s).pin (PresentedFrame.programLengthPin s i))
  let program := WalkFields.programSlice p (by decide) length (PresentedDirectory.capacity s)
  let fields := WalkFields.plan p.store fields (productArea s cells extra) (by decide) p.fee
    (fun off i => p.source.pin (p.code off i)) program
    (WalkFields.sizeProgram p (by decide) length (PresentedDirectory.capacity s)) next
  let charge := fun (fuel calls blocks : Nat) => PresentedWalk.chargePlan s 64 cells w ⟨fuel.toUInt32,0,calls.toUInt32,blocks.toUInt32⟩
  (⟨WalkHashOps.plan p hashing (by decide) charge fields⟩ : TapeWalk.Handlers _)

def receipt (s : PresentedFrame.Shape) (cells extra : Nat) : FinalReceipt.Ports (Machine s cells extra) :=
  let w := workspace extra
  ⟨(PresentedWalk.receipt s 64 cells w).pin,(PresentedWalk.counters s 64 cells w).pin,PresentedWalk.zero s 64 cells w⟩

/-- Admission, structural scan, installation, execution and terminal
publication share one pin file. Each supplied opcode arm operates on it. -/
def execute (s : PresentedFrame.Shape) (cells extra : Nat) (arms : TapeWalk.Handlers (Machine s cells extra)) :
    Body (Machine s cells extra) :=
  PresentedWalk.body s 64 cells (workspace extra) (by decide) (fresh s cells extra) (handlers s cells extra arms)

private def initialStore (s : PresentedFrame.Shape) (cells extra : Nat) := run (fresh s cells extra)
private def fillStore (s : PresentedFrame.Shape) (cells extra : Nat) := (freshStep s cells extra).evaluate

@[csimp] private theorem initialStore_fast : initialStore=fillStore := by
  funext s cells extra f;exact (freshStep s cells extra).correct f

private def seedStore (s : PresentedFrame.Shape) (cells w : Nat) := run (PresentedWalk.seed s 64 cells w)
private def seedValues (s : PresentedFrame.Shape) (cells w : Nat) (f : Frame (PresentedWalk.size s 64 cells w)) :=
  some (PresentedWalk.seedFrame s 64 cells w f)

@[csimp] private theorem seedStore_fast : seedStore=seedValues := by
  funext s cells w f;exact PresentedWalk.seedFrame_eq ..

/-- Install the checked scan on the original caller before initializing
its bank descriptors and entering the mounted instruction walker. -/
def afterScan (s : PresentedFrame.Shape) (cells extra : Nat) (arms : TapeWalk.Handlers (Machine s cells extra))
    (f : Frame (Machine s cells extra)) (scanned : Frame (PresentedScan.size s)) := do
  let w := workspace extra
  let scan := PresentedWalk.scanned s 64 cells w
  let installed ← initialStore s cells extra (scan.put f scanned)
  let start ← seedStore s cells w installed
  let word := fun row => (PresentedWalk.word s 64 cells w row).pin
  let a := PresentedWalk.arms s 64 cells w (by decide) (handlers s cells extra arms)
  ControlBranch.eval (TapeWalk.plan (PresentedWalk.pins s 64 cells w) a
    (word DirectoryMachine.position) (word DirectoryMachine.mainSize)) start

/-- Select a branch on its live pins before constructing its opcode program. -/
def evaluate (s : PresentedFrame.Shape) (cells extra : Nat) (arms : TapeWalk.Handlers (Machine s cells extra))
    (f : Frame (Machine s cells extra)) :=
  let scan := PresentedWalk.scanned s 64 cells (workspace extra)
  (run (PresentedScan.body s) (scan.get f)).bind (afterScan s cells extra arms f)

theorem evaluate_eq (s : PresentedFrame.Shape) (cells extra : Nat) (arms : TapeWalk.Handlers (Machine s cells extra))
    (f : Frame (Machine s cells extra)) : run (execute s cells extra arms) f = evaluate s cells extra arms f := by
  rw [execute,PresentedWalk.body_eq]
  exact Option.bind_map

def body (s : PresentedFrame.Shape) (cells extra : Nat) (arms : TapeWalk.Handlers (Machine s cells extra)) :=
  FinalReceipt.close (execute s cells extra arms) (receipt s cells extra)

def fromFrame (s : PresentedFrame.Shape) (auth : Frame (PresentedFrame.size s)) (ticks : UInt32) (cells extra : Nat) :=
  (PresentedWalk.scanned s 64 cells (workspace extra)).put (fun _ => false) (PresentedScan.fromFrame s auth ticks)

/-- Only the authenticated spend inputs and the original budget are
loaded here. Executable code, bank declarations, counters, and the final
receipt all come from the program. -/
def input (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) (cells extra : Nat) :
    Frame (Size (PresentedFrame.shape script stream item control annex) cells extra) :=
  let s := PresentedFrame.shape script stream item control annex
  let raw := fromFrame s (PresentedFrame.input script stream item control annex) ticks cells extra
  (FinalReceipt.input _).put (fun _ => false) raw

theorem receipt_eq (s : PresentedFrame.Shape) (cells extra : Nat) (arms : TapeWalk.Handlers (Machine s cells extra))
    (f : Frame (Size s cells extra)) :
    FinalReceipt.observe (run (body s cells extra arms) f) =
      ((run (PresentedWalk.body s 64 cells (workspace extra) (by decide) (fresh s cells extra) (handlers s cells extra arms))
        ((FinalReceipt.input _).get f)).map (fun g => FinalReceipt.observation
          (bits ((PresentedWalk.receipt s 64 cells (workspace extra)).get g))
          (bits ((PresentedWalk.counters s 64 cells (workspace extra)).get g))
          (g (PresentedWalk.zero s 64 cells (workspace extra))))).getD CSource.ReleasePublic.zero :=
  FinalReceipt.close_eq ..

end RegScript.NanoBase.PresentedExecution
