import WalkUnaryRoute

/-! Family d scanner branches for SIGHASH flags, compact register
sources, and selectors with an extra source byte. -/
namespace RegScript.RV64.SailProof.WalkBatch.Unary

open BatchId Verifier

noncomputable section

def sourceArgs (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 13) 0)) 19 (op.plus (w 10) 0)
  put (put t 11 (op.plus (w 2) 8)) 10 (op.plus (w 12) 0)

def sourceResult (op : Alu) (w : Registers) (src : Nat) :=
  let field := op.mask src 255
  let ok := op.ltU field 15
  let bit := op.xor ok 1
  let t := put (put (put w 10 src) 11 field) 10 ok
  put (put t 10 bit) 10 (op.join (w 8) bit)

structure ScanCode (code : List Insn) (start byte : Nat) : Prop extends Code code start where
  flags : ∀ w, runSegment code rv 1 (start+265) w =
    if w 8 = 0 then .tail (address (start+418)) w else .tail (address (start+266)) w
  single : ∀ op w, runSegment code op 2 (start+266) w =
    .tail (address (start+541)) (put w 11 (op.plus 0 1))
  skip : ∀ op w, runSegment code op 1 (start+541) w =
    .tail (address (start+542)) (put w 10 (op.plus (w 12) 0))
  extended : ∀ op w, runSegment code op 2 (start+458) w =
    let t := put w 15 (op.plus 0 15)
    if w 11 ≠ t 15 then .tail (address (start+573)) t else .tail (address (start+460)) t
  direct : ∀ w, runSegment code rv 1 (start+573) w =
    if w 8 ≠ 0 then .tail (address (start+355)) w else .tail (address (start+574)) w
  complete : ∀ op w, runSegment code op 2 (start+355) w =
    .tail (address (start+154)) (put w 10 (op.plus 0 1))
  prepare : ∀ op w, runSegment code op 6 (start+460) w =
    runSegment code op 2 (start+464) (sourceArgs op w)
  call : Replay.callTarget code (start+464) = some (address byte)
  valid : ∀ w, runSegment code rv 1 (start+466) w =
    if w 10 = 0 then .tail (address (start+154)) w else .tail (address (start+467)) w
  check : ∀ op w, runSegment code op 6 (start+467) w =
    .read 1 (op.plus (w 2) 8) fun src =>
      let t := sourceResult op w src
      if w 8 ≠ 0 then .tail (address (start+154)) t else .tail (address (start+473)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Unary
