import Link.Epilogue
import Link.Spills

/-! read_fse validates the first four bits before the frequency loop.
  The short error paths share the reload sequence and return zero. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

def slots : List (Nat × Nat) :=
  [(1,200),(8,192),(9,184),(18,176),(19,168),(20,160),(21,152),(22,144),
    (23,136),(24,128),(25,120)]

def logRegs (op : Alu) (w : Registers) (x : Nat) :=
  let low := op.mask x 15
  put (put (put w 16 x) 15 low) 8 (op.plus low 5)

structure Code (code : List Insn) (start : Nat) : Prop where
  save : ∀ op w, runSegment code op 12 start w =
    let sp := op.plus (w 2) (2^64-208)
    Spill.save op w sp (.tail (address (start+12)) (put w 2 sp)) slots
  length : ∀ op w, runSegment code op 2 (start+12) w =
    .read 8 (op.plus (w 10) 8) fun n =>
      if n = 0 then .tail (address (start+20)) (put w 9 n)
      else .tail (address (start+14)) (put w 9 n)
  data : ∀ op w, runSegment code op 2 (start+14) w =
    .read 8 (op.plus (w 10) 0) fun p =>
      if p = 0 then .tail (address (start+20)) (put w 21 p)
      else .tail (address (start+16)) (put w 21 p)
  log : ∀ op w, runSegment code op 4 (start+16) w =
    .read 1 (op.plus (w 21) 0) fun x =>
      let t := logRegs op w x
      if w 13 ≥ t 8 then .tail (address (start+35)) t else .tail (address (start+20)) t
  fail : ∀ op w, runSegment code op 2 (start+20) w =
    .tail (address (start+22)) (put (put w 11 (op.plus 0 0)) 10 (op.plus (op.plus 0 0) 0))
  pop : Link.Epilogue code (start+22) 208 slots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
