import WalkHelper
import WalkPolicyPhysical
import BatchCursor

/-! The packed bank scan uses a 48-byte frame with four spills.
  Stack slots 0, 4, 8, 14 and 15 hold the selector, bound bank, distance,
  age and requested bank. The cursor call has a null age output. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Bank

def layout : Helper :=
  ⟨48, 16, [(1,40), (8,32), (9,24), (18,16)], by decide, by decide, by decide,
    by decide, by decide, by decide⟩

def arguments (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 18) 0)) 12 (op.plus (w 13) 0)

structure Entry (code : List Insn) (start site : Nat) : Prop where
  dst : ∀ op w, runSegment code op 2 (start+528) w =
    let t := put w 12 (op.plus 0 15)
    if w 8 ≠ op.plus 0 15 then .tail (address (start+570)) t else .tail (address (start+530)) t
  reject : ∀ op w, runSegment code op 2 (start+530) w =
    .tail (address (start+545)) (put w 10 (op.plus 0 0))
  mode : ∀ op w, runSegment code op 3 (start+570) w =
    let t := arguments op w
    if w 14 = 0 then .tail (address (start+576)) t else .tail (address (start+573)) t
  call : Replay.callTarget code (start+573) = some (address site)
  back : ∀ w, runSegment code rv 1 (start+575) w = .tail (address (start+545)) w

def initial (op : Alu) (w : Registers) :=
  let t := put (put (put w 18 (op.plus (w 12) 0)) 8 (op.plus (w 11) 0)) 9 (op.plus (w 10) 0)
  put (put t 10 (op.mask (w 12) 15)) 11 (op.plus 0 160)

def pair (op : Alu) (w : Registers) (x y : Nat) := put (put w 10 x) 11 (op.plus 0 y)

def aged (op : Alu) (w : Registers) (x : Nat) :=
  put (put (put w 10 x) 11 (op.mask x 248)) 12 (op.plus 0 240)

def skip (op : Alu) (w : Registers) :=
  put (put (put w 11 (op.plus 0 1)) 10 (op.plus (w 8) 0)) 12 (op.plus 0 0)

structure Code (code : List Insn) (site byte take word : Nat) : Prop where
  push : layout.prologue code site
  init : ∀ op w, runSegment code op 7 (site+5) w =
    let t := initial op w
    .write 1 (op.plus (w 2) 15) (op.byte (t 10)) <|
      if w 12 < t 11 then .tail (address (site+17)) t else .tail (address (site+12)) t
  bank : Batch.WordSite code (site+12) (site+73) byte 15
  group : ∀ op w, runSegment code op 3 (site+17) w =
    let t := pair op w (op.mask (w 18) 240) 64
    if t 10 = t 11 then .tail (address (site+25)) t else .tail (address (site+20)) t
  last : ∀ op w, runSegment code op 3 (site+20) w =
    let t := pair op w (op.mask (w 18) 255) 166
    if t 10 = t 11 then .tail (address (site+25)) t else .tail (address (site+23)) t
  first : ∀ op w, runSegment code op 2 (site+23) w =
    let t := put w 11 (op.plus 0 160)
    if w 10 ≠ t 11 then .tail (address (site+67)) t else .tail (address (site+25)) t
  age : Batch.WordSite code (site+25) (site+73) byte 14
  short : ∀ op w, runSegment code op 4 (site+30) w =
    .read 1 (op.plus (w 2) 14) fun x =>
      let t := aged op w x
      if t 11 ≠ t 12 then .tail (address (site+40)) t else .tail (address (site+34)) t
  skip : ∀ op w, runSegment code op 5 (site+34) w =
    runSegment code op 2 (site+37) (Bank.skip op w)
  take : Replay.callTarget code (site+37) = some (address take)
  back : ∀ w, runSegment code rv 1 (site+39) w = .tail (address (site+73)) w
  far : ∀ op w, runSegment code op 2 (site+40) w =
    let t := put w 11 (op.plus 0 255)
    if w 10 = t 11 then .tail (address (site+69)) t else .tail (address (site+42)) t
  relative : ∀ op w, runSegment code op 2 (site+42) w =
    let t := put w 11 (op.plus 0 248)
    if w 10 ≠ t 11 then .tail (address (site+67)) t else .tail (address (site+44)) t
  ok : ∀ op w, runSegment code op 2 (site+67) w =
    .tail (address (site+73)) (put w 10 (op.plus 0 1))
  distance : ∀ op w, runSegment code op 4 (site+69) w =
    runSegment code op 2 (site+71) (Batch.wordArgs op w 8)
  read : Replay.callTarget code (site+71) = some (address word)
  pop : Link.Epilogue code (site+73) layout.size layout.regs

def binding (op : Alu) (w : Registers) (d src arg : Nat) :=
  let t := put (put (put w 10 d) 11 (op.signed 32 src)) 12 (op.signed 32 arg)
  put (put t 13 (op.plus (w 2) 4)) 14 (op.plus 0 0)

def result (op : Alu) (w : Registers) (got want : Nat) :=
  let t := put (put w 10 (op.signed 32 got)) 11 want
  let x := op.xor (t 10) want
  put (put t 10 x) 10 (op.ltU x 1)

structure Relative (code : List Insn) (site word cursor : Nat) : Prop where
  selector : Batch.WordSite code (site+44) (site+73) word 0
  distance : Batch.WordSite code (site+49) (site+73) word 8
  setup : ∀ op w, runSegment code op 7 (site+54) w =
    .read 8 (op.plus (w 9) 352) fun d =>
    .read 4 (op.plus (w 2) 0) fun src =>
    .read 4 (op.plus (w 2) 8) fun arg =>
      runSegment code op 2 (site+59) (binding op w d src arg)
  call : Replay.callTarget code (site+59) = some (address cursor)
  room : address (site+61) < 2^64
  status : ∀ w, runSegment code rv 1 (site+61) w =
    if w 10 = 0 then .tail (address (site+73)) w else .tail (address (site+62)) w
  compare : ∀ op w, runSegment code op 5 (site+62) w =
    .read 4 (op.plus (w 2) 4) fun got =>
    .read 1 (op.plus (w 2) 15) fun want =>
      .tail (address (site+73)) (result op w got want)

structure Reader (text : List Nat) (start site byte take word cursor : Nat) : Prop where
  entry : Entry (loadLinked text 0) start site
  code : Code (loadLinked text 0) site byte take word
  relative : Relative (loadLinked text 0) site word cursor
  byte : Link.Leaf text byte rsByteBytes
  take : Link.Leaf text take rsTakeBytes
  word : Link.Leaf text word ulebBytes
  cursor : ∃ l, Batch.Cursor (loadLinked text 0) l cursor
  exit_ : ScanExit text start

end Bank

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
