import RegScript.Nano.Walk.Batch

namespace RegScript.NanoBase.WalkBatch.Checks
open ControlBranch OperandFrame

private abbrev raw := 8*16+3*32
private abbrev base := StoreFrame.size 1 2
private abbrev total := raw+(base+32)
private def src := Product.left raw (base+32)
private def rest := Product.right raw (base+32)
private def machine := rest.inside (Product.left base 32)
private def out := rest.inside (Product.right base 32)
private def lane (n : Fin 4) := out.inside (Layout.slice (8*n.val) (by have := n.isLt; omega) : Layout 8 32)

private def ports : WalkBatch.Ports raw total 1 2 :=
  ⟨src,fun pc i => ⟨(pc%16)*8+i.val,by have := i.isLt; unfold raw; omega⟩,
    fun _ i => src.pin ⟨128+i.val,by unfold raw;omega⟩,
    fun _ i => src.pin ⟨160+i.val,by unfold raw;omega⟩,
    fun _ i => src.pin ⟨192+i.val,by unfold raw;omega⟩,machine⟩

private def seed (code : List UInt8) (arity mask : Nat) : Frame total :=
  src.put (fun _ => false) (fun i => if i.val<128 then
    (code[i.val/8]?.getD 0).toBitVec.getLsbD (i.val%8)
    else if i.val<160 then arity.testBit (i.val-128)
    else if i.val<192 then mask.testBit (i.val-160)
    else (1:Nat).testBit (i.val-192))

private def bump (port : Layout 8 total) : Body total :=
  port.link ((List.finRange 8).foldr (fun i tail => .branch i ((.literal i false : Body 8).seq tail)
    (.literal i true)) .skip)

private def fee (fuel calls : Nat) := (Body.repeatN fuel (bump (lane 0))).seq (.repeatN calls (bump (lane 1)))

private def invoke (id : Nat) : Plan total :=
  if id=0 then .action (bump (lane 3)) else .action .reject

private def observe (f : Frame total) := (List.finRange 4).map (fun i => (CandidateProbe.bits ((lane i).get f)).toNat)

private def seedBank (f : Frame total) : Frame total :=
  let b := StoreFrame.bank (0 : Fin 1) 2
  let head := machine.inside (StoreFrame.bankConfig (0 : Fin 1) 2)
  let base := head.put f (fun i => decide (i.val=0 ∨ i.val=13 ∨ i.val=77))
  let newest := (machine.inside (b.slots 0)).put base (BankProgram.encodeValue 520 [119])
  (machine.inside (b.slots 1)).put newest (BankProgram.encodeValue 520 [66])

private def test (code : List UInt8) (arity := 1) (mask := 0) (call := invoke) (width := code.length) :=
  let walk := WalkBatch.plan ports fee code.head! 0 width call
  (evalVector walk (Vector.ofFn (seedBank (seed code arity mask)))).map fun v =>
    let f := readVector v
    (observe f,valueOf (machine.inside ((StoreFrame.store 1 2).register 0)) f)

-- Two zero-argument records and a terminator in ID position.
#guard test [93,0,0,255] 0 == some ([2,2,0,2],[])
#guard test [93,0,0] 0 == none
#guard test [93,0,1,255] 0 == none

-- A standalone call has already paid dispatch. RESTORE preserves the
-- pre-argument register unless the result mask exports it.
#guard test [93,0,0,2,42,43,255] == some ([3,1,0,1],[42,43])
#guard test [92,0,0,2,42,43] == some ([2,0,0,1],[42,43])
#guard test [94,0,0,2,42,43] == some ([2,0,0,1],[])
#guard test [94,0,0,2,42,43] 1 1 == some ([2,0,0,1],[42,43])

-- Relative moves across three records visit ages 1, 0, 0.
#guard test [93,0,1,2,0,1,1,0,1,0,255] == some ([9,3,0,3],[119])
#guard test [93,0,2,1,255] == some ([3,1,0,1],[66])
#guard test [93,0,1,1,255] == none
#guard test [93,0,2,2,255] == none

-- A nested call leaves the enclosing record position intact.
private def nested (id : Nat) : Plan total :=
  (invoke id).seq (WalkBatch.plan ports fee 92 4 2 invoke)

#guard test [93,0,0,255,92,0] 0 0 nested 4 == some ([2,2,0,4],[])

end RegScript.NanoBase.WalkBatch.Checks
