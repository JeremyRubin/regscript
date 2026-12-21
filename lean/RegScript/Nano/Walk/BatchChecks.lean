import RegScript.Nano.Batch.Scope

namespace RegScript.NanoBase.WalkBatch.Checks
open ControlBranch OperandFrame

private abbrev raw := 8*16+32
private abbrev base := StoreFrame.size 1 2
private abbrev total := raw+(base+(WalkBatch.width+32))
private def src := Product.left raw (base+(WalkBatch.width+32))
private def rest := Product.right raw (base+(WalkBatch.width+32))
private def machine := rest.inside (Product.left base (WalkBatch.width+32))
private def more := rest.inside (Product.right base (WalkBatch.width+32))
private def work := more.inside (Product.left WalkBatch.width 32)
private def out := more.inside (Product.right WalkBatch.width 32)
private def lane (n : Fin 4) := out.inside (Layout.slice (8*n.val) (by have := n.isLt; omega) : Layout 8 32)

private def ports : WalkBatch.Ports raw total 1 2 :=
  ⟨src,fun pc i => ⟨(pc%16)*8+i.val,by have := i.isLt; unfold raw; omega⟩,
    fun i => src.pin ⟨128+i.val,by have := i.isLt; unfold raw; omega⟩,machine,work⟩

private def seed (code : List UInt8) : Frame total :=
  src.put (fun _ => false) (fun i => if i.val<128 then
    (code[i.val/8]?.getD 0).toBitVec.getLsbD (i.val%8) else (1:Nat).testBit (i.val-128))

private def bump (port : Layout 8 total) : Body total :=
  port.link ((List.finRange 8).foldr (fun i tail => .branch i ((.literal i false : Body 8).seq tail)
    (.literal i true)) .skip)

private def fee (fuel calls : Nat) := (Body.repeatN fuel (bump (lane 0))).seq (.repeatN calls (bump (lane 1)))

private def invoke (id : Nat) (ord : Layout 8 total) : Plan total :=
  if id=0 then .action ((ord.load (lane 2) (fun i => .pin i) (List.finRange 8)).seq (bump (lane 3)))
  else .action .reject

private def observe (f : Frame total) := (List.finRange 4).map (fun i => (CandidateProbe.bits ((lane i).get f)).toNat)

private def seedBank (f : Frame total) : Frame total :=
  let b := StoreFrame.bank (0 : Fin 1) 2
  let head := machine.inside (StoreFrame.bankConfig (0 : Fin 1) 2)
  let base := head.put f (fun i => decide (i.val=0 ∨ i.val=13 ∨ i.val=77))
  let newest := (machine.inside (b.slots 0)).put base (BankProgram.encodeValue 520 [119])
  (machine.inside (b.slots 1)).put newest (BankProgram.encodeValue 520 [66])

private def test (code : List UInt8) (call := invoke) :=
  (evalVector (WalkBatch.plan ports fee 0 code.length (scopedCall ports call)) (Vector.ofFn (seedBank (seed code)))).map fun v =>
    let f := readVector v
    (observe f,valueOf (machine.inside ((StoreFrame.store 1 2).register 0)) f)

-- Two visits, each containing two zero-argument calls. Metadata costs
-- one tick, each record costs one dispatch. The final ordinal is one.
#guard test [176,62,1,2,0,0,0,0] == some ([5,4,1,4],[])
#guard test [176,62,1,2,0,0,0,1] == none

-- One literal record, including the fee for a two-byte value.
#guard test [176,62,0,5,1,0,0,0,2,42,43] == some ([4,1,0,1],[42,43])
-- Visit bank ages 1, 0, 0. The register ends with the newest byte.
#guard test [176,62,0,9,1,1,0,0,1,2,0,1,1,0,1,0] == some ([11,3,0,3],[119])
-- Reaching age 1 on two separate visits requires the per-visit reset.
#guard test [176,62,1,3,1,1,0,0,1,2] == some ([9,2,1,2],[66])
#guard test [176,62,0,3,1,1,0,0,1,1] == none
#guard test [176,62,0,3,1,1,0,0,1,4] == none

-- Overwriting the borrowed visit and record cursor inside a callee
-- preserves the next record and repeat count across its return.
private def overwrite (id : Nat) (ord : Layout 8 total) : Plan total :=
  (invoke id ord).seq (.action ((.literal (ord.pin 0) true : Body total).seq
    (.literal ((byteCursor work).pin 3) true)))

#guard test [176,62,1,2,0,0,0,0] overwrite == some ([5,4,1,4],[])

end RegScript.NanoBase.WalkBatch.Checks
