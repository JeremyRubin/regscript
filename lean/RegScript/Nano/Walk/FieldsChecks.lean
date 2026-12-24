import RegScript.Nano.Walk.Reduction
import RegScript.Nano.Walk.Meter
import RegScript.ReleaseOrdinary

namespace RegScript.NanoBase.WalkFields.Checks
open OperandFrame ReleaseMachine ControlBranch

private abbrev Grid := StoreFrame.size 8 1
private abbrev FieldWork := WalkFields.width+(WalkReduction.width+ExecMeter.Width)
private abbrev Tail := FieldWork + ProductALU.width
private abbrev Capacity := 526
private abbrev Pins := 64 + Capacity*8
private def src := Product.left Pins (Grid+Tail)
private def rest := Product.right Pins (Grid+Tail)
private def store := rest.inside (Product.left Grid Tail)
private def work := rest.inside (Product.right Grid Tail)
private def more := work.inside (Product.left FieldWork ProductALU.width)
private def product := work.inside (Product.right FieldWork ProductALU.width)
private def fields := more.inside (Product.left WalkFields.width (WalkReduction.width+ExecMeter.Width))
private def math := more.inside (Product.right WalkFields.width (WalkReduction.width+ExecMeter.Width))
private def reductionScratch := math.inside (Product.left WalkReduction.width ExecMeter.Width)
private def meter := math.inside (Product.right WalkReduction.width ExecMeter.Width)
private def counters := store.inside (StoreFrame.counters 8 1)

private def host : ReleaseMachine.Host :=
  ⟨⟨id,id,id,fun _ _ _ _ => false,fun _ _ => none,0,0,0⟩,[],fun _ _ => false,
    fun _ _ _ _ => none⟩

private def check (head : UInt8) (args : Bytes) (a b : Bytes) (ord : Option Nat) (ticks : Nat) (suffix : Bytes := []) :=
  let code := head::args
  let leafBytes := code ++ suffix
  let st : State := { registers := fun i => if i=0 then a else if i=1 then b else [], remaining := ticks }
  let raw := src.put (fun _ => false) fun i =>
    if i.val < 64 then leafBytes.length.testBit i.val
    else (leafBytes[(i.val-64)/8]?.getD 0).toBitVec.getLsbD ((i.val-64)%8)
  let f := store.put raw (StoreFrame.encode 8 1 st (fun _ => 0) ord)
  let wire := fun (pc : Nat) (i : Fin 8) => (⟨64+(pc%Capacity)*8+i.val,by
    have := i.isLt; unfold Pins Capacity; omega⟩ : Fin Pins)
  let bytes := fun pc i => src.pin (wire pc i)
  let fee := fun (n : Nat) => WalkMeter.body counters meter ⟨n.toUInt32,0,0,0⟩
  let length := src.inside (Product.left 64 (Capacity*8))
  let ports : WalkPayload.Ports Pins _ 8 1 := ⟨src,wire,wire,0,length,store,output fields,fee⟩
  let program := programSlice ports (by decide) length.pin Capacity
  let leaf := if head.toNat/16=10 then
    WalkReduction.plan bytes store fields reductionScratch (by decide) fee head 0 code.length
    else plan store fields product (by decide) fee bytes program (sizeProgram ports (by decide) length.pin Capacity)
      (fun _ _ _ => .action .reject) head 0 code.length
  let result := evalVector leaf
    (Vector.ofFn f)
  let observed := result.map fun v =>
    let g := readVector v
    (valueOf (store.inside ((StoreFrame.store 8 1).register 0)) g,
      (ExecMeter.unpack (CandidateProbe.bits (counters.get g))).remaining.toNat)
  let expected := (ReleaseMachine.ordinary {host with program := leafBytes} ord.toList 0 head args st).map fun s => (s.registers 0,s.remaining)
  observed == expected

#guard check 48 [16,2,7] [235,71] [] none 2 && check 48 [128,1,2] [0,198,27] [] none 1
#guard check 48 [208,0,1] [21,87,33] [] (some 2) 1 && check 48 [208,0,1] [1] [] none 5
#guard check 48 [0,2,8] [3] [] none 3 && check 48 [16,0,0] [] [] none 1
#guard check 48 [0x8f,0,4] [] [] none 1 && check 48 [0x8f,1,4] [] [] none 1
#guard check 48 [0xcf,0,1] [] [] (some 2) 1 && check 48 [0xcf,0,1] [] [] none 1
#guard check 176 [11,15] [] [] none 0
#guard check 176 [11,15] [1] [] none 0 (List.replicate 255 0)
#guard check 176 [0,0,0,4,3] [235] [] none 1 && check 176 [0,0,0,4,3] [235] [] none 0
#guard check 176 [0x16,0,4,0,1] [] [] none 1 && check 176 [0x17,0,4,0,1] [] [] (some 0) 1
#guard check 176 [0x16,0,4,0,1] [] [] none 1 (List.replicate 250 0 ++ [77])
#guard check 176 [0x17,0,4,0,1] [] [] (some 1) 1 (List.replicate 250 0 ++ [77,88])
#guard check 176 [0x16,0,0,2,8] [] [] none 65 (List.replicate 520 77)
#guard check 176 [0x16,0,0,2,9] [] [] none 66 (List.replicate 520 77)
#guard check 144 [0,26,1] [239,119] [] none 4 && check 144 [0,26,1] [239,119] [] none 3
#guard check 144 [2,7,0] [] [17] none 1 && check 144 [0,7,8] [17] [] none 1
#guard check 144 [1,4,3] (List.range 21 |>.map Nat.toUInt8) [] none 33
#guard check 144 [1,255,0] (List.replicate 64 255) [] none 64
#guard check 64 [0,1,5,2] [9] [23] none 0 && check 64 [0,1,0,1] [9] [0] none 0
#guard check 64 [0,1,7,1] [9] [1] none 0 && check 64 [0,1,1,2] [1] [2] none 0
#guard check 64 [0,1,64,8] [] [8] none 0 && check 64 [0,1,64,8] [1] [] none 0

#guard check 160 [0,77,1] [3,77,200] [] none 0 && check 160 [0,1,139] [3,4] [5,6] none 0
#guard check 160 [0,0,0] [255,1] [] none 0 && check 160 [0,0,1] [255,1] [] none 0
#guard check 160 [0,1,147] [1] [2] none 0 && check 160 [0,1,155] [1] [2] none 0
#guard check 160 [0,1,163] [1] [2] none 0 && check 160 [0,1,171] [1] [2] none 0
#guard check 160 [0,1,128] [1] [] none 0 && check 160 [0,8,7] [] [] none 0
#guard check 160 [0,0,48] [1] [] none 0 && check 160 [0,0,1] (List.replicate 65 1) [] none 0

end RegScript.NanoBase.WalkFields.Checks
