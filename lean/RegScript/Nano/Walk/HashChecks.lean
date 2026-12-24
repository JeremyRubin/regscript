import RegScript.Nano.Walk.HashOps
import RegScript.Nano.Walk.Meter
import RegScript.ReleaseOrdinary
import RegScript.ReleaseControl

namespace RegScript.NanoBase.WalkHashOps.Checks
open OperandFrame ReleaseMachine ControlBranch

private abbrev Raw := 32*8
private abbrev Grid := StoreFrame.size 8 3
private abbrev Tail := WalkHashOps.width+(64+ExecMeter.Width)
private abbrev Total := Raw+(Grid+Tail)
private def src := Product.left Raw (Grid+Tail)
private def rest := Product.right Raw (Grid+Tail)
private def store := rest.inside (Product.left Grid Tail)
private def extra := rest.inside (Product.right Grid Tail)
private def scratch := extra.inside (Product.left WalkHashOps.width (64+ExecMeter.Width))
private def fields := extra.inside (Product.right WalkHashOps.width (64+ExecMeter.Width))
private def cursor := fields.inside (Product.left 64 ExecMeter.Width)
private def meter := fields.inside (Product.right 64 ExecMeter.Width)
private def counters := store.inside (StoreFrame.counters 8 3)
private def host : ReleaseMachine.Host :=
  ⟨⟨Hash.sha256,id,id,fun _ _ _ _ => false,fun _ _ => none,0,0,0⟩,[],fun _ _ => false,
    fun _ _ _ _ => none⟩

private def check (head : UInt8) (args stream : Bytes) (regs : List Bytes) (stack : List Bytes) (fuel : Nat) :=
  let code := head::args
  let st : State := {
    registers := fun i => regs[i.val]?.getD []
    stream := stream
    banks := [⟨⟨4,3,true⟩,stack⟩]
    remaining := fuel }
  let input := src.put (fun _ => false) (fun i =>
    (if i.val/8<16 then code[i.val/8]?.getD 0 else stream[i.val/8-16]?.getD 0).toBitVec.getLsbD (i.val%8))
  let f := store.put input (StoreFrame.encode 8 3 st (fun _ => 0) none)
  let wire := fun base pc (j : Fin 8) => (⟨8*((base+pc)%32)+j.val,by have := j.isLt;unfold Raw;omega⟩ : Fin Raw)
  let charge := fun (ticks calls blocks : Nat) => WalkMeter.body counters meter ⟨ticks.toUInt32,0,calls.toUInt32,blocks.toUInt32⟩
  let p : WalkPayload.Ports Raw Total 8 3 := ⟨src,wire 0,wire 16,stream.length,cursor,store,
    store.inside ((StoreFrame.store 8 3).register 14),fun n => charge n 0 0⟩
  let actual := (evalVector (plan p scratch (by decide) (fun ticks calls blocks => .action (charge ticks calls blocks)) (fun _ _ _ => .action .reject) head 0 code.length)
    (Vector.ofFn f)).map fun v =>
      let g := readVector v
      let bk := StoreFrame.bank (0 : Fin 8) 3
      let cells := (((List.finRange 3).take (number g (store.inside bk.count).pin)).reverse).map
        (fun i => valueOf (store.inside (bk.slots i)) g)
      (valueOf (store.inside ((StoreFrame.store 8 3).register 0)) g,number g cursor.pin,cells,
        ExecMeter.unpack (CandidateProbe.bits (counters.get g)))
  let expected := (ReleaseMachine.ordinary host [] 0 head args st).map fun s =>
    (s.registers 0,stream.length-s.stream.length,(s.banks.head?.map Bank.values).getD [],ExecMeter.ofState s)
  actual == expected

-- A plural selector consumes the two newest cells oldest first. The
-- following short-bank operand must see the remainder.
#guard check 96 [2,129,64] [] [[]] [[1],[2],[3]] 20
#guard check 96 [1,130] [] [[]] [[1],[2]] 20
#guard check 16 [0x46,129,64] [] [[]] [[1],[2],[3]] 20
-- HASH with a single register packs its count and digest width.
#guard check 0x10 [0x3f,0] [] [[0,1,2]] [] 5 && check 0x10 [0x3f,0] [] [[0,1,2]] [] 0
-- The standalone double-hash plan is unreachable on admitted tapes.
#guard ReleaseControl.policyMarker 0x0e
#guard check 176 [14,0] [] [[0,1,2]] [] 5 && check 176 [14,0] [] [[0,1,2]] [] 3
#guard check 224 [0,1,5,1,1,2] [] [[11,22],[3],[55,66]] [] 60
#guard check 224 [0,1,3,1,0] [] [[11,22],[3]] [] 60
#guard check 112 [0,1,130,1,255] [11,22,31,41,51,61] [[15],[3]] [] 80
#guard check 112 [0,1,2,1,2] [31,41,51,61] [[15],[2],[11,22]] [] 80
#guard check 112 [0,1,2,1,2] [31,41] [[15],[2],[11,22]] [] 80
#guard check 112 [0,1,0,1,2] [] [[15],[1,0],[11,22]] [] 80

end RegScript.NanoBase.WalkHashOps.Checks
