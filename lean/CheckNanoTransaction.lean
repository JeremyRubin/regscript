import RegScript.Nano.Walk.Transaction
import RegScript.Nano.Walk.Meter
import RegScript.ReleaseOrdinary

open RegScript RegScript.NanoBase
open RegScript.NanoBase.ControlBranch RegScript.NanoBase.OperandFrame

namespace TxCheck

private def tx (version lock seq : UInt32) : Host.Tx :=
  ⟨version,lock,[⟨Vector.replicate 32 3,2,⟨17,[0x51]⟩,42⟩,
    ⟨Vector.replicate 32 7,8,⟨31,[0,1,2]⟩,seq⟩],[⟨11,[0x52]⟩,⟨29,[0x53]⟩]⟩
private abbrev Raw := 96*8
private abbrev Grid := StoreFrame.size 8 2
private abbrev Work := Grid+(WalkTransaction.width+(64+ExecMeter.Width))

private def check (t : Host.Tx) (ann : Option Bytes) (ops : List (UInt8 × Bytes)) (v : Bytes) (fuel : Nat) : Bool := Id.run do
  let s := TransactionFields.shape t
  let k := TransactionFields.total s*8
  let src := Product.left Raw (k+Work)
  let rest := Product.right Raw (k+Work)
  let raw := rest.inside (Product.left k Work)
  let machine := rest.inside (Product.right k Work)
  let store := machine.inside (Product.left Grid (WalkTransaction.width+(64+ExecMeter.Width)))
  let extra := machine.inside (Product.right Grid (WalkTransaction.width+(64+ExecMeter.Width)))
  let work := extra.inside (Product.left WalkTransaction.width (64+ExecMeter.Width))
  let money := extra.inside (Product.right WalkTransaction.width (64+ExecMeter.Width))
  let cursor := money.inside (Product.left 64 ExecMeter.Width)
  let meter := money.inside (Product.right 64 ExecMeter.Width)
  let counters := store.inside (StoreFrame.counters 8 2)
  let state : ReleaseMachine.State := {registers := fun i => if i.val=1 then v else [], remaining := fuel}
  let wire := fun pc (j : Fin 8) => (⟨8*(pc%96)+j.val,by have := j.isLt; unfold Raw; omega⟩ : Fin Raw)
  let p := (⟨src,wire,wire,0,cursor,store,store.inside ((StoreFrame.store 8 2).register 14),fun (ticks : Nat) =>
    WalkMeter.body counters meter ⟨ticks.toUInt32,0,0,0⟩⟩ : WalkPayload.Ports Raw _ 8 2)
  let seq := (t.inputs[1]?.map (·.sequence)).getD 0
  let leaf := (List.range 32).map Nat.toUInt8
  let host : ReleaseMachine.Host := ⟨⟨Hash.sha256,id,id,fun _ _ _ _ => false,Host.sighash Hash.sha256 t 1 leaf ann,
    t.lockTime,seq,t.version.toNat⟩,fun _ _ => false,fun _ _ _ _ => none⟩
  let code := ops.flatMap (fun (h,as) => h::as)
  let fs := src.put (fun _ => false) fun i =>
    let b := i.val/8
    (if b<32 then code[b]?.getD 0 else if b<64 then leaf[b-32]?.getD 0 else (ann.getD [])[b-64]?.getD 0).toBitVec.getLsbD (i.val%8)
  let frame := store.put (raw.put fs (TransactionFields.encode t 1)) (StoreFrame.encode 8 2 state (fun _ => 0) none)
  let mut action : Plan _ := .action (WalkTransaction.initializeCache work)
  let mut expected := some state
  let mut at_ := 0
  for (h,args) in ops do
    action := action.seq (WalkTransaction.plan (s:=s) (ann:=ann.map List.length) p work raw (fun i j => src.pin (wire (32+i.val) j))
      (fun i j => src.pin (wire (64+i.val) j)) (by decide)
      (fun _ _ _ => WalkValue.fail) h at_ (1+args.length))
    expected := expected.bind (ReleaseMachine.ordinary host [] at_ h args)
    at_ := at_+1+args.length
  let hardware := (evalVector action (Vector.ofFn frame)).map fun vals =>
    let g := readVector vals
    (valueOf (store.inside ((StoreFrame.store 8 2).register 0)) g,number g (WalkTransaction.site work).pin,
      number g (WalkTransaction.mask work).pin,ExecMeter.unpack (CandidateProbe.bits (counters.get g)))
  return hardware == expected.map (fun r => (r.registers 0,r.cache.site.toNat,r.cache.mask.toNat,ExecMeter.ofState r))

end TxCheck

def main : IO Unit := do
  let t := TxCheck.tx 2 500000001 (0x400000+10)
  let tests : List (UInt8 × Bytes) := [(0x11,[]),(0x1c,[0x00,0x65,0xcd,0x1d]),
    (0x1d,[10]),(0x1d,[11]),(0x12,[1]),(0x1d,[0]),(0x1d,[0x80]),
    (0x1d,[128,0]),(0x1d,[128,0,0]),(0x1d,[0,0,0,0,0,0])]
  for (mode,arg) in tests do
    unless TxCheck.check t none [(0xb0,[mode,1])] arg 100 do throw (IO.userError s!"timelock {mode} {arg}")
  unless TxCheck.check (TxCheck.tx 1 200 20) none [(0xb0,[0x12,1])] [1] 10 do throw (IO.userError "version")
  unless TxCheck.check (TxCheck.tx 2 200 20) none [(0xb0,[0x11,1])] [128,0] 10 do throw (IO.userError "unsigned height")
  unless TxCheck.check t none [(0xd0,[127])] [] 100 do throw (IO.userError "reserved flag")
  unless TxCheck.check t none [(0xd0,[0x82])] [] 24 do throw (IO.userError "sighash budget")
  for flag in ([0,1,2,3,129,130,131] : Bytes) do
    unless TxCheck.check t (some [0x50,1]) [(0xd0,[flag])] [] 100 do throw (IO.userError s!"signature mode {flag}")
  unless TxCheck.check t none [(0xd0,[130]),(0xd0,[130]),(0xd0,[0xc2]),(0xd0,[130])]
    [] 200 do throw (IO.userError "position change or cache hit")
  for v in ([[],[0],[1],[0x81],[0x40],[0,1]] : List Bytes) do
    unless TxCheck.check t none [(0xd0,[1]),(0xd0,[0x51])] v 100 do
      throw (IO.userError s!"positioned register hash type {v}")
  IO.println "28 transaction opcode sequences matched release, including register types and position changes"
