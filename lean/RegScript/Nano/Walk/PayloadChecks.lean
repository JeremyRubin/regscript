import RegScript.Nano.Walk.Payload
import RegScript.Nano.Walk.Meter
import RegScript.ReleaseOrdinary

namespace RegScript.NanoBase.WalkPayload.Checks
open OperandFrame ReleaseMachine

private abbrev Raw := 24*8
private abbrev Grid := StoreFrame.size 1 2
private abbrev Tail := Width+(64+ExecMeter.Width)
private abbrev Total := Raw+(Grid+Tail)
private def src := Product.left Raw (Grid+Tail)
private def rest := Product.right Raw (Grid+Tail)
private def store := rest.inside (Product.left Grid Tail)
private def more := rest.inside (Product.right Grid Tail)
private def row := more.inside (Product.left Width (64+ExecMeter.Width))
private def fields := more.inside (Product.right Width (64+ExecMeter.Width))
private def cursor := fields.inside (Product.left 64 ExecMeter.Width)
private def meter := fields.inside (Product.right 64 ExecMeter.Width)
private def counters := store.inside (StoreFrame.counters 1 2)

private def wire (base pc : Nat) (i : Fin 8) : Fin Raw :=
  ⟨((base+pc)%24)*8+i.val,by have := i.isLt; unfold Raw; omega⟩

private def ports (len : Nat) : Ports Raw Total 1 2 :=
  ⟨src,wire 0,wire 8,len,cursor,store,row,fun (fee : Nat) => WalkMeter.body counters meter ⟨fee.toUInt32,0,0,0⟩⟩

private def host : ReleaseMachine.Host :=
  ⟨⟨id,id,id,fun _ _ _ _ => false,fun _ _ => none,0,0,0⟩,[],fun _ _ => false,
    fun _ _ _ _ => none⟩

private def check (head : UInt8) (args stream : Bytes) (pos fuel : Nat) (stackWidth := 2) :=
  let st : State := { remaining := fuel, stream := stream.drop pos, banks := [⟨⟨stackWidth,2,false⟩,[]⟩] }
  let code := head::args
  let raw := src.put (fun _ => false) (fun i =>
    (if i.val/8<8 then code[i.val/8]?.getD 0 else stream[i.val/8-8]?.getD 0).toBitVec.getLsbD (i.val%8))
  let f := cursor.put (store.put raw (StoreFrame.encode 1 2 st (fun _ => 0) none)) (fun i => pos.testBit i.val)
  let got := (ControlBranch.evalVector (plan (ports stream.length) (by decide) (fun _ _ _ => .action .reject) head 0 code.length)
    (Vector.ofFn f)).map fun v =>
      let g := readVector v
      let dst := head.toNat%16
      let val := if h : dst<15 then valueOf (store.inside ((StoreFrame.store 1 2).register ⟨dst,h⟩)) g
        else valueOf (store.inside ((StoreFrame.bank (0 : Fin 1) 2).slots 0)) g
      (val,number g cursor.pin,(ExecMeter.unpack (CandidateProbe.bits (counters.get g))).remaining.toNat)
  let expected := (ReleaseMachine.ordinary host [] 0 head args st).map fun s =>
    let dst := head.toNat%16
    let val := if h : dst<15 then s.registers ⟨dst,h⟩ else (s.banks.head?.bind (fun b => b.values.getLast?)).getD []
    (val,stream.length-s.stream.length,s.remaining)
  got == expected

#guard check 1 [2] [0,74,15] 1 0
#guard check 1 [0] [] 0 2 && check 0 [3] [1,2] 0 3
#guard check 32 [2,11,22] [] 0 1 && check 32 [2,11,22] [] 0 0
#guard check 32 [0] [] 0 0 && check 47 [2,11,22] [] 0 1
#guard check 32 [255,0] [] 0 4 && check 32 [255,1] [] 0 4 && check 32 [255,2] [] 0 4
#guard check 32 [255,3] [] 0 4 && check 32 [255,4] [] 0 4
#guard check 32 [255,5] [] 0 4 && check 32 [255,6] [] 0 4
#guard check 32 [255,0] [] 0 3 && check 32 [255] [] 0 4 && check 32 [255,0,0] [] 0 4
#guard check 178 [1] [99,2,74,15] 1 1 && check 177 [1] [253,1,0,35] 0 1
#guard check 191 [1] [2,74,15] 0 1 && check 191 [1] [1,74] 0 1
#guard check 32 [253,0] [] 0 1 && check 32 [2,11] [] 0 1
-- The reserved timelocks are packed opcodes and consume one operand.
#guard check 0x5a [123] [] 0 0 && check 0x5b [255] [] 0 0
#guard check 0x5a [] [] 0 0 && check 0x5b [] [] 0 0

#guard check 176 [42] [88,1,2,3,4] 1 1 && check 176 [42] [1,2,3] 0 1
#guard check 176 [43] [252] 0 1 && check 176 [43] [253,0,1] 0 1
#guard check 176 [43] [254,1,0,1,0] 0 1 && check 176 [43] [255,1,0,0,0,1,0,0,128] 0 2
#guard check 176 [43] [255,1,0,0,0,1,0,0,0] 0 1 && check 176 [43] [254,0,1,0,0] 0 1

end RegScript.NanoBase.WalkPayload.Checks
