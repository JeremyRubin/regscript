import RegScript.Nano.Walk.Sum
import RegScript.Nano.Walk.Meter
import RegScript.ReleaseOrdinary

namespace RegScript.NanoBase.WalkFields.Checks
open OperandFrame ReleaseMachine ControlBranch

private abbrev Grid := StoreFrame.size 8 1
private abbrev Tail := WalkFields.width+(WalkSum.width+ExecMeter.Width)
private abbrev Total := 40+(Grid+Tail)
private def src := Product.left 40 (Grid+Tail)
private def rest := Product.right 40 (Grid+Tail)
private def store := rest.inside (Product.left Grid Tail)
private def more := rest.inside (Product.right Grid Tail)
private def fields := more.inside (Product.left WalkFields.width (WalkSum.width+ExecMeter.Width))
private def math := more.inside (Product.right WalkFields.width (WalkSum.width+ExecMeter.Width))
private def sum := math.inside (Product.left WalkSum.width ExecMeter.Width)
private def meter := math.inside (Product.right WalkSum.width ExecMeter.Width)
private def counters := store.inside (StoreFrame.counters 8 1)

private def host : ReleaseMachine.Host :=
  ⟨⟨id,id,id,fun _ _ _ _ => false,fun _ _ => none,0,0,0⟩,fun _ _ => false,
    fun _ _ _ _ => none,0,fun _ _ => none⟩

private def check (head : UInt8) (args : Bytes) (a b : Bytes) (ord : Option Nat) (ticks : Nat) :=
  let code := head::args
  let st : State := { registers := fun i => if i=0 then a else if i=1 then b else [], remaining := ticks }
  let raw := src.put (fun _ => false) (fun i => (code[i.val/8]?.getD 0).toBitVec.getLsbD (i.val%8))
  let f := store.put raw (StoreFrame.encode 8 1 st (fun _ => 0) ord)
  let bytes := fun (pc : Nat) (i : Fin 8) => src.pin ⟨(pc%5)*8+i.val,by have := i.isLt; omega⟩
  let fee := fun (n : Nat) => WalkMeter.body counters meter ⟨n.toUInt32,0,0,0⟩
  let leaf := if head.toNat/16=10 then
    WalkSum.plan src (fun pc i => ⟨(pc%5)*8+i.val,by have := i.isLt; omega⟩) store
      (fields.inside (Product.right (Width+Width) Width)) sum (by decide) fee head 0 code.length
    else plan store fields (by decide) fee bytes (fun _ _ _ => .action .reject) head 0 code.length
  let result := evalVector leaf
    (Vector.ofFn f)
  let observed := result.map fun v =>
    let g := readVector v
    (valueOf (store.inside ((StoreFrame.store 8 1).register 0)) g,
      (ExecMeter.unpack (CandidateProbe.bits (counters.get g))).remaining.toNat)
  let expected := (ReleaseMachine.ordinary host ord.toList 0 head args st).map fun s => (s.registers 0,s.remaining)
  observed == expected

#guard check 48 [0,2,7,2] [235,71] [] none 2 && check 48 [128,1,2,2] [0,198,27] [] none 1
#guard check 48 [192,0,1,2] [21,87,33] [] (some 2) 1 && check 48 [192,0,1,2] [1] [] none 5
#guard check 48 [0,2,8,1] [3] [] none 3 && check 48 [0,0,0,2] [] [] none 1
#guard check 144 [0,1,3,4] [239,119] [] none 4 && check 144 [0,1,3,4] [239,119] [] none 3
#guard check 144 [0,0,9,1] [0,0] [] none 7 && check 144 [0,8,8,1] [17] [] none 7
#guard check 64 [0,1,5,2] [9] [23] none 0 && check 64 [0,1,0,1] [9] [0] none 0
#guard check 64 [0,1,7,1] [9] [1] none 0 && check 64 [0,1,1,2] [1] [2] none 0
#guard check 64 [0,1,64,8] [] [8] none 0 && check 64 [0,1,64,8] [1] [] none 0

#guard check 160 [0,77,2] [3,77,200] [] none 3 && check 160 [0,77,2] [3,77,200] [] none 2
#guard check 160 [0,0,1] [255,1] [] none 2 && check 160 [0,0,2] [255,1] [] none 2
#guard check 160 [0,8,8] [] [] none 0 && check 160 [0,8,0] [] [] none 0
#guard check 160 [0,0,2] (List.replicate 64 255) [] none 64 && check 160 [0,0,2] (List.replicate 65 1) [] none 99

end RegScript.NanoBase.WalkFields.Checks
