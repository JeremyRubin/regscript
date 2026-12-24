import RegScript.Nano.Meter.Fee
import RegScript.Nano.Presented.Scan
import RegScript.Nano.Control.ConditionFrame
import RegScript.Nano.Control.RoutineTape
import RegScript.Nano.Control.TapeWalk
import RegScript.Nano.Walk.Arithmetic
import RegScript.Nano.Walk.Bank
import RegScript.Nano.Walk.Equal
import RegScript.Nano.Walk.Encoding
import RegScript.Nano.Walk.Batch
import RegScript.Nano.Walk.MeterEvaluation
import RegScript.Nano.Walk.Ordinary
import RegScript.Nano.Walk.Stack

namespace RegScript.NanoBase.PresentedWalk
open OperandFrame

/-- Persistent program and directory, raw control registers, execution
meter scratch, and the shared VM store. Other opcode bodies share the
extension without displacing any caller-visible register. -/
private abbrev controlSize := 162+8*RoutineDepth.repeatLimit
private abbrev controls := ExecMeter.Width+ConditionFrame.scratchWidth
private abbrev charges := controls+WalkOrdinary.width
private abbrev rest (bs cs extra : Nat) := charges+(MeteredCall.Size bs cs false+extra)
abbrev size (s : PresentedFrame.Shape) (bs cs extra : Nat) := PresentedScan.size s+(controlSize+rest bs cs extra)

def scanned (s : PresentedFrame.Shape) (bs cs extra : Nat) := Product.left (PresentedScan.size s) (controlSize+rest bs cs extra)
private def more (s : PresentedFrame.Shape) (bs cs extra : Nat) := Product.right (PresentedScan.size s) (controlSize+rest bs cs extra)
private def ctrl (s : PresentedFrame.Shape) (bs cs extra : Nat) := (more s bs cs extra).inside (Product.left controlSize _)
private def heap (s : PresentedFrame.Shape) (bs cs extra : Nat) := (more s bs cs extra).inside (Product.right controlSize _)
private def billing (s : PresentedFrame.Shape) (bs cs extra : Nat) := (heap s bs cs extra).inside (Product.left charges _)
private def controlWork (s : PresentedFrame.Shape) (bs cs extra : Nat) := (billing s bs cs extra).inside (Product.left controls WalkOrdinary.width)
def rowWork (s : PresentedFrame.Shape) (bs cs extra : Nat) := (billing s bs cs extra).inside (Product.right controls WalkOrdinary.width)
def meter (s : PresentedFrame.Shape) (bs cs extra : Nat) := (controlWork s bs cs extra).inside (Product.left ExecMeter.Width ConditionFrame.scratchWidth)
def test (s : PresentedFrame.Shape) (bs cs extra : Nat) := (controlWork s bs cs extra).inside (Product.right ExecMeter.Width ConditionFrame.scratchWidth)
private def engine (s : PresentedFrame.Shape) (bs cs extra : Nat) := (heap s bs cs extra).inside (Product.right charges _)
def arithmetic (s : PresentedFrame.Shape) (bs cs extra : Nat) := (engine s bs cs extra).inside (Product.left (MeteredCall.Size bs cs false) extra)
def extension (s : PresentedFrame.Shape) (bs cs extra : Nat) := (engine s bs cs extra).inside (Product.right (MeteredCall.Size bs cs false) extra)
def store (s : PresentedFrame.Shape) (bs cs extra : Nat) := WalkArithmetic.machine (arithmetic s bs cs extra)
def counters (s : PresentedFrame.Shape) (bs cs extra : Nat) := (store s bs cs extra).inside (StoreFrame.counters bs cs)
def receipt (s : PresentedFrame.Shape) (bs cs extra : Nat) := (scanned s bs cs extra).inside (PresentedScan.receipt s)


private theorem adjacent (a b : Nat) : before (Product.left a b) (Product.right a b) := by
  intro i; simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]

private theorem outside (a : Layout n k) (b : Layout m k) (c : Layout t m) (off : before a b) :
    before a (b.inside c) := by
  intro i; simp [Layout.inside,off i]

private theorem siblings (base : Layout n k) (x : Layout a n) (y : Layout b n) (h : before x y) :
    before (base.inside x) (base.inside y) := by
  intro i; simp [Layout.inside,base.read_pin,h i]

private theorem scanned_heap (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (scanned s bs cs extra) (heap s bs cs extra) := outside _ _ _ (adjacent _ _)

theorem scanned_extension (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (scanned s bs cs extra) (extension s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (scanned_heap s bs cs extra))

theorem scanned_store (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (scanned s bs cs extra) (store s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (outside _ _ _ (outside _ _ _ (scanned_heap s bs cs extra))))

theorem extension_store (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (extension s bs cs extra) (store s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (before_symm _ _ (siblings (engine s bs cs extra) _ _ (adjacent _ _))))

theorem store_work (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (store s bs cs extra) (rowWork s bs cs extra) := by
  have off : before (billing s bs cs extra) (engine s bs cs extra) :=
    siblings (heap s bs cs extra) _ _ (adjacent _ _)
  have work : before (rowWork s bs cs extra) (engine s bs cs extra) :=
    fun i => off ((Product.right controls WalkOrdinary.width).pin i)
  exact before_symm _ _ (outside _ _ _ (outside _ _ _ (outside _ _ _ work)))

private def cap (s : PresentedFrame.Shape) := PresentedDirectory.capacity s

def controlField (s : PresentedFrame.Shape) (bs cs extra off w : Nat) (h : off+w≤controlSize) :=
  (ctrl s bs cs extra).inside (Layout.slice off h : Layout w controlSize)

theorem controlField_before (s : PresentedFrame.Shape) (bs cs extra x y a b : Nat)
    (xa : x+a≤controlSize) (yb : y+b≤controlSize) (gap : x+a≤y ∨ y+b≤x) :
    before (controlField s bs cs extra x a xa) (controlField s bs cs extra y b yb) := by
  apply siblings
  intro i
  have := i.isLt
  have apart : ¬(y≤x+i.val ∧ x+i.val<y+b) := by omega
  simp [Layout.slice,apart]

private theorem ctrl_store (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (ctrl s bs cs extra) (store s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (outside _ _ _ (outside _ _ _ (siblings (more s bs cs extra) _ _ (adjacent _ _)))))

theorem controlField_store (s : PresentedFrame.Shape) (bs cs extra x a : Nat) (xa : x+a≤controlSize) :
    before (controlField s bs cs extra x a xa) (store s bs cs extra) :=
  fun i => ctrl_store s bs cs extra ((Layout.slice x xa).pin i)

theorem controlField_extension (s : PresentedFrame.Shape) (bs cs extra x a : Nat) (xa : x+a≤controlSize) :
    before (controlField s bs cs extra x a xa) (extension s bs cs extra) := by
  have off : before (ctrl s bs cs extra) (heap s bs cs extra) := siblings (more s bs cs extra) _ _ (adjacent _ _)
  have rest : before (ctrl s bs cs extra) (extension s bs cs extra) := outside _ _ _ (outside _ _ _ off)
  exact fun i => rest ((Layout.slice x xa).pin i)

theorem scanned_rowWork (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (scanned s bs cs extra) (rowWork s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (scanned_heap s bs cs extra))

theorem extension_rowWork (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (extension s bs cs extra) (rowWork s bs cs extra) := by
  have across := before_symm _ _ (siblings (heap s bs cs extra) _ _ (adjacent _ _))
  have from_ : before (extension s bs cs extra) (billing s bs cs extra) :=
    fun i => across ((Product.right (MeteredCall.Size bs cs false) extra).pin i)
  exact outside _ _ _ from_

theorem controlField_rowWork (s : PresentedFrame.Shape) (bs cs extra x a : Nat) (xa : x+a≤controlSize) :
    before (controlField s bs cs extra x a xa) (rowWork s bs cs extra) := by
  have rest : before (ctrl s bs cs extra) (rowWork s bs cs extra) :=
    outside _ _ _ (outside _ _ _ (siblings (more s bs cs extra) _ _ (adjacent _ _)))
  exact fun i => rest ((Layout.slice x xa).pin i)

theorem scanned_arithmetic (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (scanned s bs cs extra) (arithmetic s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (scanned_heap s bs cs extra))

theorem extension_arithmetic (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (extension s bs cs extra) (arithmetic s bs cs extra) :=
  before_symm _ _ (siblings (engine s bs cs extra) _ _ (adjacent _ _))

theorem controlField_arithmetic (s : PresentedFrame.Shape) (bs cs extra x a : Nat) (xa : x+a≤controlSize) :
    before (controlField s bs cs extra x a xa) (arithmetic s bs cs extra) := by
  have rest : before (ctrl s bs cs extra) (arithmetic s bs cs extra) :=
    outside _ _ _ (outside _ _ _ (siblings (more s bs cs extra) _ _ (adjacent _ _)))
  exact fun i => rest ((Layout.slice x xa).pin i)

theorem scanned_controlField (s : PresentedFrame.Shape) (bs cs extra x a : Nat) (xa : x+a≤controlSize) :
    before (scanned s bs cs extra) (controlField s bs cs extra x a xa) :=
  outside _ _ _ (outside _ _ _ (adjacent _ _))

def position (s : PresentedFrame.Shape) (bs cs extra : Nat) := controlField s bs cs extra 0 32 (by decide)
def endPos (s : PresentedFrame.Shape) (bs cs extra : Nat) := controlField s bs cs extra 32 32 (by decide)
def origin (s : PresentedFrame.Shape) (bs cs extra : Nat) := controlField s bs cs extra 64 32 (by decide)
def streamPosition (s : PresentedFrame.Shape) (bs cs extra : Nat) := controlField s bs cs extra 96 64 (by decide)
def loopIndex (s : PresentedFrame.Shape) (bs cs extra : Nat) (i : Fin RoutineDepth.repeatLimit) :=
  controlField s bs cs extra (162+8*i.val) 8 (by have := i.isLt; unfold controlSize; omega)

def condition (s : PresentedFrame.Shape) (bs cs extra : Nat) := (ctrl s bs cs extra).pin 160
def zero (s : PresentedFrame.Shape) (bs cs extra : Nat) := (ctrl s bs cs extra).pin 161

def directory (s : PresentedFrame.Shape) (bs cs extra : Nat) :=
  (scanned s bs cs extra).inside (PresentedScan.program s)

def word (s : PresentedFrame.Shape) (bs cs extra : Nat) (row : DirectoryMachine.Row) :=
  (directory s bs cs extra).inside (DirectoryMachine.words (cap s) row)

/-- Every live interval is bounded by the program capacity. The dummy
pin allows the same total port function on untaken speculative arms. -/
def wire (s : PresentedFrame.Shape) (j : Nat) (i : Fin 8) : Fin (PresentedScan.size s) :=
  if hj : j<cap s then ((PresentedScan.program s).inside (DirectoryMachine.bytes (cap s))).pin
    ⟨8*j+i.val,by have := i.isLt; omega⟩ else (PresentedScan.receipt s).pin 64

def streamByte (s : PresentedFrame.Shape) (bs cs extra : Nat) (r : Fin s.stream) (i : Fin 8) : Fin (size s bs cs extra) :=
  let more := Product.right (CandidateHeader.size s.candidate) (PresentedFrame.rows s*8)
  let row : Fin (PresentedFrame.rows s) := ⟨1+s.annex.getD 0+r.val,by have := r.isLt; unfold PresentedFrame.rows; omega⟩
  ((scanned s bs cs extra).inside (PresentedScan.authenticated s)).pin (more.pin (Compile.wire row i))

def loadByte (s : PresentedFrame.Shape) (bs cs extra : Nat) (slot : Fin 16) (pc : Nat) : Body (size s bs cs extra) :=
  (scanned s bs cs extra).load ((store s bs cs extra).inside (StoreFrame.instructionLayout bs cs slot))
    (fun i => .pin (wire s pc i)) (List.finRange 8)

def pins (s : PresentedFrame.Shape) (bs cs extra : Nat) : TapeWalk.Pins (cap s) (size s bs cs extra) :=
  let scan := scanned s bs cs extra
  let tape := ScanMachine.tape (cap s) (PresentedAdmission.size s+1)
  let table := (scan.inside tape).inside (RecordTape.table (cap s))
  ⟨table,table,fun j i => scan.pin (wire s j i),position s bs cs extra,
    endPos s bs cs extra,origin s bs cs extra,(store s bs cs extra).pin (StoreFrame.ordinalPresent bs cs),
    (store s bs cs extra).inside (StoreFrame.ordinalLayout bs cs),loopIndex s bs cs extra,condition s bs cs extra,streamPosition s bs cs extra,s.stream,
    (word s bs cs extra DirectoryMachine.routines).pin,
    fun r => (word s bs cs extra (DirectoryMachine.routineRow r 0)).pin,
    fun r => (word s bs cs extra (DirectoryMachine.routineRow r 1)).pin⟩

def charge (s : PresentedFrame.Shape) (bs cs extra : Nat) (delta : ExecMeter.Counters) : Body (size s bs cs extra) :=
  WalkMeter.body (counters s bs cs extra) (meter s bs cs extra) delta

def cost (s : PresentedFrame.Shape) (bs cs extra : Nat) (fuel dispatched : Nat) : Body (size s bs cs extra) :=
  charge s bs cs extra ⟨fuel.toUInt32,dispatched.toUInt32,0,0⟩

private theorem meter_engine (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (meter s bs cs extra) (engine s bs cs extra) := by
  have separated : before (billing s bs cs extra) (engine s bs cs extra) :=
    siblings (heap s bs cs extra) _ _ (adjacent _ _)
  exact fun i => separated ((Product.left controls WalkOrdinary.width).pin
    ((Product.left ExecMeter.Width ConditionFrame.scratchWidth).pin i))

theorem meter_arithmetic (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (meter s bs cs extra) (arithmetic s bs cs extra) :=
  outside _ _ _ (meter_engine s bs cs extra)

theorem meter_store (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (meter s bs cs extra) (store s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (outside _ _ _ (meter_engine s bs cs extra)))

theorem scanned_meter (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (scanned s bs cs extra) (meter s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (outside _ _ _ (scanned_heap s bs cs extra)))

theorem controlField_meter (s : PresentedFrame.Shape) (bs cs extra x a : Nat) (room : x+a≤controlSize) :
    before (controlField s bs cs extra x a room) (meter s bs cs extra) := by
  have off : before (ctrl s bs cs extra) (heap s bs cs extra) := siblings (more s bs cs extra) _ _ (adjacent _ _)
  have layout : before (ctrl s bs cs extra) (meter s bs cs extra) :=
    outside _ _ _ (outside _ _ _ (outside _ _ _ off))
  exact fun i => layout ((Layout.slice x room).pin i)

theorem arithmetic_meter (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (arithmetic s bs cs extra) (meter s bs cs extra) :=
  before_symm _ _ (outside _ _ _ (meter_engine s bs cs extra))

theorem extension_meter (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (extension s bs cs extra) (meter s bs cs extra) :=
  before_symm _ _ (outside _ _ _ (meter_engine s bs cs extra))

private theorem test_engine (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (test s bs cs extra) (engine s bs cs extra) := by
  have separate : before (billing s bs cs extra) (engine s bs cs extra) :=
    siblings (heap s bs cs extra) _ _ (adjacent _ _)
  exact fun i => separate ((Product.left controls WalkOrdinary.width).pin
    ((Product.right ExecMeter.Width ConditionFrame.scratchWidth).pin i))

theorem test_store (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (test s bs cs extra) (store s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (outside _ _ _ (test_engine s bs cs extra)))

theorem scanned_test (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (scanned s bs cs extra) (test s bs cs extra) :=
  outside _ _ _ (outside _ _ _ (outside _ _ _ (scanned_heap s bs cs extra)))

theorem extension_test (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    before (extension s bs cs extra) (test s bs cs extra) :=
  before_symm _ _ (outside _ _ _ (test_engine s bs cs extra))

theorem controlField_test (s : PresentedFrame.Shape) (bs cs extra x a : Nat) (room : x+a≤controlSize) :
    before (controlField s bs cs extra x a room) (test s bs cs extra) := by
  have off : before (ctrl s bs cs extra) (heap s bs cs extra) := siblings (more s bs cs extra) _ _ (adjacent _ _)
  have layout : before (ctrl s bs cs extra) (test s bs cs extra) :=
    outside _ _ _ (outside _ _ _ (outside _ _ _ off))
  exact fun i => layout ((Layout.slice x room).pin i)

theorem conditionSlot (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    (controlField s bs cs extra 160 1 (by decide)).pin 0=condition s bs cs extra := rfl

def chargePlan (s : PresentedFrame.Shape) (bs cs extra : Nat) (delta : ExecMeter.Counters) : ControlBranch.Plan (size s bs cs extra) :=
  let lanes := counters s bs cs extra
  let work := meter s bs cs extra
  have off : before work lanes := outside _ _ _ (meter_store s bs cs extra)
  WalkMeter.plan lanes work delta (before_symm work lanes off) off

def fee (s : PresentedFrame.Shape) (bs cs extra : Nat) : ControlBranch.Fee (size s bs cs extra) :=
  let lanes := counters s bs cs extra
  let work := meter s bs cs extra
  have off : before work lanes := outside _ _ _ (meter_store s bs cs extra)
  ⟨fun fuel => WalkMeter.checked lanes work ⟨fuel.toUInt32,0,0,0⟩ (before_symm work lanes off) off⟩

def costPlan (s : PresentedFrame.Shape) (bs cs extra fuel dispatched : Nat) :=
  chargePlan s bs cs extra ⟨fuel.toUInt32,dispatched.toUInt32,0,0⟩

def batchPorts (s : PresentedFrame.Shape) (bs cs extra : Nat) : WalkBatch.Ports (PresentedScan.size s) (size s bs cs extra) bs cs :=
  { source := scanned s bs cs extra
    bytes := wire s
    arity i := (word s bs cs extra (DirectoryMachine.arityRow i)).pin
    returns i := (word s bs cs extra (DirectoryMachine.returnsRow i)).pin
    counts i := (word s bs cs extra (DirectoryMachine.bankRow i 4)).pin
    state := store s bs cs extra }

def arms (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs) (a : TapeWalk.Handlers (size s bs cs extra)) :=
  let rows : WalkOrdinary.Ports _ _ bs cs := ⟨scanned s bs cs extra,wire s,store s bs cs extra,rowWork s bs cs extra⟩
  let local_ := (arithmetic s bs cs extra).inside MeteredArithmetic.caller
  let row := (local_.inside ArithmeticFrame.first).inside (Product.left OperandFrame.Width 64)
  let other := (local_.inside ArithmeticFrame.second).inside (Product.left OperandFrame.Width 64)
  have disjoint : before row other := by
    have slots : before (local_.inside ArithmeticFrame.first) (local_.inside ArithmeticFrame.second) :=
      siblings local_ _ _ (by
        intro i;have := i.isLt;simp [ArithmeticFrame.first,ArithmeticFrame.second,Layout.slice];omega)
    exact outside _ _ _ (fun i => slots ((Product.left OperandFrame.Width 64).pin i))
  let simple (h : UInt8) (pc len : Nat) := if h.toNat/16=12 then
    WalkEqual.plan (store s bs cs extra) short (scanned s bs cs extra) (wire s) row other
      (fun amount => cost s bs cs extra amount 0) (h.toNat%16) pc len else
    match h.toNat/16 with
    | 5 => if h=82 then WalkOrdinary.verify rows short (store_work s bs cs extra) pc len
      else a.ordinary h pc len
    | _ => a.ordinary h pc len
  let stack := WalkStack.plan (store s bs cs extra) row short
    (fun j i => (scanned s bs cs extra).pin (wire s j i)) (fun fuel => cost s bs cs extra fuel 0)
  let policy (h k : UInt8) (pc len : Nat) : ControlBranch.Plan (size s bs cs extra) :=
    if WalkArithmetic.handles k.toNat then
      .action (WalkArithmetic.body (scanned s bs cs extra) (wire s) (arithmetic s bs cs extra) short h k pc len)
    else if 0x2c≤k.toNat ∧ k.toNat≤0x2e then
      WalkEncoding.plan (store s bs cs extra) row other disjoint short (fun fuel => cost s bs cs extra fuel 0)
        (fun j i => (scanned s bs cs extra).pin (wire s j i)) (h.toNat%16) k.toNat pc len
    else match WalkOrdinary.decode k.toNat with
      | some op =>
        let regular := WalkOrdinary.plan rows short (store_work s bs cs extra) op h pc len
        if k.toNat=11 then .word (fun i => rows.source.pin (rows.wire (pc+2) i)) 255
          (fun v => if v.toUInt8=15 then a.ordinary h pc len else regular)
        else regular
      | none => if 24≤k.toNat ∧ k.toNat≤26 then stack (h.toNat%16) k.toNat pc len else a.ordinary h pc len
  let bank := WalkBank.plan (store s bs cs extra) (fun j i => (scanned s bs cs extra).pin (wire s j i))
    (fun fuel => cost s bs cs extra fuel 0)
  let batch := batchPorts s bs cs extra
  (⟨⟨simple⟩,policy,bank,(WalkBatch.plan batch (cost s bs cs extra)),costPlan s bs cs extra 1 1,fun amount => costPlan s bs cs extra amount 0,
    fun pc => {
      body := fun _ => (loadByte s bs cs extra 1 pc).seq (ConditionFrame.body bs cs short (store s bs cs extra)
      (test s bs cs extra) (condition s bs cs extra))
      evaluate := fun f => (run (loadByte s bs cs extra 1 pc) f).bind
        (ConditionFrame.evaluate bs cs short (store s bs cs extra) (test s bs cs extra) (condition s bs cs extra))
      correct := fun f => by
        rw [run]
        exact congrArg (Option.bind (run (loadByte s bs cs extra 1 pc) f)) (funext fun g =>
          ConditionFrame.evaluate_eq _ _ _ _ _ _ g (before_symm _ _ (test_store s bs cs extra))) }⟩ : TapeWalk.Arms (size s bs cs extra))

/-- Seed the remaining budget from the admitted receipt. Dispatch, hash
counters, all cursor ages and the stream cursor begin at zero, including on early SUCCESS. -/
def seed (s : PresentedFrame.Shape) (bs cs extra : Nat) : Body (size s bs cs extra) :=
  (((ctrl s bs cs extra).link (Product.constant (fun _ => false))).seq
    ((receipt s bs cs extra).load (counters s bs cs extra)
      (fun i => if h : i.val<32 then .pin ⟨i.val,by omega⟩ else .literal false) (List.finRange 128))).seq
    (((store s bs cs extra).inside (StoreFrame.ageFile bs cs)).link (Product.constant (fun _ => false)))

/-- The low 32 admission bits are the remaining budget. The first
instruction starts with zero dispatches, hash calls and blocks. -/
def initialCounters (entry : Frame 65) : Frame 128 := fun i =>
  if low : i.val<32 then entry ⟨i.val,by omega⟩ else false

private theorem keep {m n : Nat} (a : Layout m frame) (b : Layout n frame) (away : before a b)
    (f : Frame frame) (v : Frame n) : a.get (b.put f v)=a.get f := by
  funext i; simp only [Layout.get,Layout.put,away i]

def seedFrame (s : PresentedFrame.Shape) (bs cs extra : Nat) (f : Frame (size s bs cs extra)) :=
  ((store s bs cs extra).inside (StoreFrame.ageFile bs cs)).put
    ((counters s bs cs extra).put ((ctrl s bs cs extra).put f (fun _ => false))
      (initialCounters ((receipt s bs cs extra).get f))) (fun _ => false)

theorem seedFrame_eq (s : PresentedFrame.Shape) (bs cs extra : Nat) (f : Frame (size s bs cs extra)) :
    run (seed s bs cs extra) f=some (seedFrame s bs cs extra f) := by
  let sc := scanned s bs cs extra
  let control := ctrl s bs cs extra
  let money := receipt s bs cs extra
  let out := counters s bs cs extra
  have scCtrl : before sc control := outside _ _ _ (adjacent _ _)
  have scOut : before sc out := outside _ _ _ (scanned_store s bs cs extra)
  have cashCtrl : before money control := fun i => scCtrl ((PresentedScan.receipt s).pin i)
  have cashOut : before money out := fun i => scOut ((PresentedScan.receipt s).pin i)
  let clear := control.put f (fun _ => false)
  have unchanged : money.get clear=money.get f := keep _ _ cashCtrl _ _
  rw [seed,run,run,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some,Layout.load_all _ _ cashOut,
    Option.bind_some,Layout.link_eq,Product.constant_eq,Option.map_some]
  unfold seedFrame
  change some (((store s bs cs extra).inside (StoreFrame.ageFile bs cs)).put
    (out.put clear (fun i => (if h : i.val<32 then (Source.pin ⟨i.val,by omega⟩ : Source 65) else .literal false).read (money.get clear))) (fun _ => false))=_
  rw [unchanged]
  congr 3
  funext i
  by_cases low : i.val<32 <;> simp [low,initialCounters,Source.read,money]

theorem seed_extension (s : PresentedFrame.Shape) (bs cs extra : Nat) (f : Frame (size s bs cs extra)) :
    (extension s bs cs extra).get (seedFrame s bs cs extra f)=(extension s bs cs extra).get f := by
  let ext := extension s bs cs extra
  let control := ctrl s bs cs extra
  have off : before control (heap s bs cs extra) := siblings (more s bs cs extra) _ _ (adjacent _ _)
  have apart : before control ext := outside _ _ _ (outside _ _ _ off)
  have bank := extension_store s bs cs extra
  have out : before ext (counters s bs cs extra) := outside _ _ _ bank
  have ages : before ext ((store s bs cs extra).inside (StoreFrame.ageFile bs cs)) := outside _ _ _ bank
  exact (keep ext _ ages _ _).trans ((keep ext _ out _ _).trans (keep ext control (before_symm _ _ apart) _ _))

theorem seed_eq (s : PresentedFrame.Shape) (bs cs extra : Nat) (f : Frame (size s bs cs extra)) :
    let st := store s bs cs extra
    let slots := initialCounters ((receipt s bs cs extra).get f)
    ∃ g, run (seed s bs cs extra) f=some g ∧
      (scanned s bs cs extra).get g=(scanned s bs cs extra).get f ∧
      st.get g=(StoreFrame.ageFile bs cs).put ((StoreFrame.counters bs cs).put (st.get f) slots) (fun _ => false) ∧
      (counters s bs cs extra).get g=slots ∧
      (streamPosition s bs cs extra).get g=(fun _ => false) ∧ g (zero s bs cs extra)=false := by
  let sc := scanned s bs cs extra
  let control := ctrl s bs cs extra
  let st := store s bs cs extra
  let money := receipt s bs cs extra
  let out := counters s bs cs extra
  have scCtrl : before sc control := outside _ _ _ (adjacent _ _)
  have ctrlStore : before control st := ctrl_store s bs cs extra
  have scOut : before sc out := outside _ _ _ (scanned_store s bs cs extra)
  have ctrlOut : before control out := outside _ _ _ ctrlStore
  let clear := control.put f (fun _ => false)
  let slots := initialCounters (money.get f)
  let ages := st.inside (StoreFrame.ageFile bs cs)
  have scAges : before sc ages := outside _ _ _ (scanned_store s bs cs extra)
  have ctrlAges : before control ages := outside _ _ _ ctrlStore
  have outAges : before out ages := siblings st _ _ (StoreFrame.age_counters bs cs)
  let g := ages.put (out.put clear slots) (fun _ => false)
  have controls : control.get g=(fun _ => false) :=
    (keep _ _ ctrlAges _ _).trans ((keep _ _ ctrlOut _ _).trans (Layout.get_put ..))
  refine ⟨g,?_,(keep _ _ scAges _ _).trans ((keep _ _ scOut _ _).trans (keep _ _ scCtrl _ _)),
    ?_,(keep _ _ outAges _ _).trans (Layout.get_put ..),?_,?_⟩
  · exact seedFrame_eq ..
  · change st.get ((st.inside (StoreFrame.ageFile bs cs)).put
      ((st.inside (StoreFrame.counters bs cs)).put clear slots) (fun _ => false))=_
    rw [Layout.inside_put,Layout.get_put,Layout.inside_put,Layout.get_put,keep st control (before_symm _ _ ctrlStore)]
  · exact congrArg (Layout.get (Layout.slice 96 (by decide) : Layout 64 controlSize)) controls
  · exact congrFun controls 161

def execute (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs) (a : TapeWalk.Handlers (size s bs cs extra)) :=
  TapeWalk.body (pins s bs cs extra) (arms s bs cs extra short a)
    (word s bs cs extra DirectoryMachine.position).pin (word s bs cs extra DirectoryMachine.mainSize).pin

def body (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (initialStore : Body (size s bs cs extra)) (a : TapeWalk.Handlers (size s bs cs extra)) :=
  ((scanned s bs cs extra).link (PresentedScan.body s)).seq
    (initialStore.seq ((seed s bs cs extra).seq (execute s bs cs extra short a)))

theorem body_eq (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (initialStore : Body (size s bs cs extra)) (a : TapeWalk.Handlers (size s bs cs extra)) (f : Frame (size s bs cs extra)) :
    run (body s bs cs extra short initialStore a) f =
      ((run (PresentedScan.body s) ((scanned s bs cs extra).get f)).map ((scanned s bs cs extra).put f)).bind
        (fun g => (run initialStore g).bind (fun initialized => (run (seed s bs cs extra) initialized).bind
          (ControlBranch.eval (TapeWalk.plan (pins s bs cs extra) (arms s bs cs extra short a)
            (word s bs cs extra DirectoryMachine.position).pin (word s bs cs extra DirectoryMachine.mainSize).pin)))) := by
  have eqn {n m : Nat} (p : TapeWalk.Pins n m) (a : TapeWalk.Arms m) (start len : Fin 32 → Fin m) :
      run (TapeWalk.body p a start len) = ControlBranch.eval (TapeWalk.plan p a start len) :=
    funext (TapeWalk.body_eq p a start len)
  simp only [body,run,Layout.link_eq,execute,eqn]

end RegScript.NanoBase.PresentedWalk
