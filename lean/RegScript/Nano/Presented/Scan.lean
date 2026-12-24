import RegScript.Nano.Presented.Admission
import RegScript.Nano.Scan.Relative

namespace RegScript.NanoBase.PresentedScan
open CandidateProbe

/-- The mutable selector is separate from the persistent receipt and
directory. The scanner reuses its private arithmetic and table scratch. -/
abbrev inputs (s : PresentedFrame.Shape) := PresentedAdmission.size s+1
abbrev admission (s : PresentedFrame.Shape) := Product.left (PresentedAdmission.size s) 1
private def mode (s : PresentedFrame.Shape) := (Product.right (PresentedAdmission.size s) 1).pin 0
abbrev cap (s : PresentedFrame.Shape) := PresentedDirectory.capacity s
abbrev size (s : PresentedFrame.Shape) := ScanMachine.size (cap s) (inputs s)

private def memory (s : PresentedFrame.Shape) := (admission s).inside (PresentedAdmission.directory s)
def word (s : PresentedFrame.Shape) (r : DirectoryMachine.Row) := (memory s).inside (DirectoryMachine.words (cap s) r)
private def data (s : PresentedFrame.Shape) := (memory s).inside (DirectoryMachine.bytes (cap s))

def ports (s : PresentedFrame.Shape) : ScanMachine.Ports (cap s) (inputs s) where
  program i j := (data s).pin ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩
  banks := (word s DirectoryMachine.banks).pin
  routines := (word s DirectoryMachine.routines).pin
  cursors i := (word s (DirectoryMachine.bankRow i 4)).pin
  arities i := (word s (DirectoryMachine.arityRow i)).pin
  starts i := (word s (DirectoryMachine.routineRow i 0)).pin
  mode := mode s

inductive Segment where
  | main
  | routine (i : Fin 255)

def Segment.start : Segment → DirectoryMachine.Row
  | .main => DirectoryMachine.position
  | .routine i => DirectoryMachine.routineRow i 0

def Segment.extent : Segment → DirectoryMachine.Row
  | .main => DirectoryMachine.mainSize
  | .routine i => DirectoryMachine.routineRow i 1

def Segment.definition : Segment → Bool | .main => false | .routine _ => true

/-- Each alias scans from the stored body's address. -/
def Segment.mode (seg : Segment) (pc : Nat) : Option Nat :=
  if seg.definition then some pc else none

abbrev host (s : PresentedFrame.Shape) := ScanMachine.caller (cap s) (inputs s)
def receipt (s : PresentedFrame.Shape) := ((host s).inside (admission s)).inside (PresentedAdmission.receipt s)
def program (s : PresentedFrame.Shape) := (host s).inside (memory s)
def retained (s : PresentedFrame.Shape) := (host s).inside (admission s)

private theorem wordPath (h : Layout b c) (a : Layout d b) (dir : Layout k d) (w : Layout v k) (f : Frame c) :
    ((a.inside dir).inside w).get (h.get f)=w.get (dir.get ((h.inside a).get f)) := rfl

private theorem pinPath (h : Layout b c) (a : Layout d b) (dir : Layout k d) (w : Layout v k) (f : Frame c) (i : Fin v) :
    h.get f (((a.inside dir).inside w).pin i)=(dir.get ((h.inside a).get f)) (w.pin i) := rfl

section
attribute [local irreducible] PresentedAdmission.size DirectoryMachine.size PresentedDirectory.capacity
  ScanMachine.caller PresentedAdmission.directory DirectoryMachine.words DirectoryMachine.bytes

theorem portWord (s : PresentedFrame.Shape) (f : Frame (size s)) (r : DirectoryMachine.Row) :
    (word s r).get ((host s).get f) =
      (DirectoryMachine.words (cap s) r).get ((PresentedAdmission.directory s).get ((retained s).get f)) :=
  wordPath (host s) (admission s) (PresentedAdmission.directory s) (DirectoryMachine.words (cap s) r) f

theorem portByte (s : PresentedFrame.Shape) (f : Frame (size s)) (i : Fin (cap s)) (j : Fin 8) :
    (host s).get f ((ports s).program i j) =
      ((PresentedAdmission.directory s).get ((retained s).get f))
        (DirectoryFile.dataPin (DirectoryMachine.file (cap s)) i j) :=
  pinPath (host s) (admission s) (PresentedAdmission.directory s) (DirectoryMachine.bytes (cap s)) f
    ⟨8*i.val+j.val,by have := i.isLt;have := j.isLt;omega⟩

end

def authenticated (s : PresentedFrame.Shape) :=
  ((host s).inside (admission s)).inside (PresentedAdmission.authenticated s)

/-- The receipt validity bit gates every scan. A failed debit cannot
produce a successful main marker. -/
def prepare (s : PresentedFrame.Shape) : Body (size s) :=
  .seq (((host s).inside (admission s)).link (PresentedAdmission.body s))
    (.branch ((receipt s).pin 64) .skip .reject)

def window (s : PresentedFrame.Shape) (seg : Segment) : Body (size s) :=
  .seq (.literal ((host s).pin (mode s)) seg.definition)
    (ScanMachine.window (ports s) (word s seg.start).pin (word s seg.extent).pin)

abbrev Indices (s : PresentedFrame.Shape) := Fin (min (cap s) 255)

def earlyPin (s : PresentedFrame.Shape) : Fin (size s) :=
  ((ScanMachine.tape (cap s) (inputs s)).inside (RecordTape.table (cap s))).pin (ProgramFrame.stopPin (cap s))

def intervals (s : PresentedFrame.Shape) : List (Indices s) → Body (size s)
  | [] => window s .main
  | i::is =>
    let count := fun j => (host s).pin ((word s DirectoryMachine.routines).pin j)
    let check := window s (.routine (i.castLE (Nat.min_le_right ..)))
    let active := DirectoryCode.greater count i.val check (.literal (earlyPin s) false) 32 (Nat.le_refl _)
    active.seq (.branch (earlyPin s) .skip (intervals s is))

/-- Only declared rows are read. A marker stops the directory scan
before any later routine or main can change the outcome. -/
def body (s : PresentedFrame.Shape) : Body (size s) :=
  (prepare s).seq (intervals s (List.finRange (min (cap s) 255)))

/-- Early SUCCESS keeps the pooled entry/directory receipt. Other
successfully scanned mains pass control to the supplied execution body. -/
def dispatch (s : PresentedFrame.Shape) (execute : Body (size s)) :=
  (body s).seq (.branch (earlyPin s) .skip execute)

theorem dispatch_eq (s : PresentedFrame.Shape) (execute : Body (size s)) (f : Frame (size s)) :
    run (dispatch s execute) f =
      (run (body s) f).bind (fun checked => if checked (earlyPin s) then some checked else run execute checked) := by
  change (run (body s) f).bind _ = _
  apply congrArg ((run (body s) f).bind)
  funext g
  rw [run]
  cases g (earlyPin s) <;> rfl

def fromFrame (s : PresentedFrame.Shape) (auth : Frame (PresentedFrame.size s)) (ticks : UInt32) :=
  ((host s).inside (admission s)).put (fun _ => false) (PresentedAdmission.fromFrame s auth ticks)

def input (script stream item control : List UInt8) (annex : Option (List UInt8)) (ticks : UInt32) :=
  fromFrame _ (PresentedFrame.input script stream item control annex) ticks

/-- Carry the public receipt with the observed main marker. A false
marker leaves ordinary execution to the continuation in dispatch. -/
def inspect (script stream item control : List UInt8) (annex : Option (List UInt8)) (ticks : UInt32) := do
  let s := PresentedFrame.shape script stream item control annex
  let verified ← run (body s) (input script stream item control annex ticks)
  let paid ← EntryProgram.unpack (bits ((receipt s).get verified))
  return (paid,verified (earlyPin s))

def presented (spent : Host.Output) (witness : List (List UInt8)) (ticks : UInt32) :=
  match witness.reverse with
  | [control,item,stream] => inspect spent.script stream item control none ticks
  | [annex,control,item,stream] => inspect spent.script stream item control (some annex) ticks
  | _ => none

private theorem funded {n frame : Nat} (src : Layout n frame) (first : Body n) (flag : Fin n) (f : Frame frame) :
    run (.seq (src.link first) (.branch (src.pin flag) .skip .reject)) f =
      (run first (src.get f)).bind (fun g => if g flag then some (src.put f g) else none) := by
  rw [run,Layout.link_eq]
  cases h : run first (src.get f) with
  | none => rfl
  | some g =>
    have yes : src.put f g (src.pin flag) = g flag := congrFun (src.get_put f g) flag
    rw [Option.map_some,Option.bind_some,Option.bind_some,run,yes]
    cases g flag <;> rfl

set_option maxRecDepth 4096 in
theorem prepare_eq (s : PresentedFrame.Shape) (f : Frame (size s)) :
    let src := (host s).inside (admission s)
    run (prepare s) f = (run (PresentedAdmission.body s) (src.get f)).bind (fun g =>
      if g ((PresentedAdmission.receipt s).pin 64) then some (src.put f g) else none) :=
  funded ((host s).inside (admission s)) (PresentedAdmission.body s) ((PresentedAdmission.receipt s).pin 64) f

end RegScript.NanoBase.PresentedScan
