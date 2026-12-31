import ExecHashPathState
import WalkExecAllBaseSource
import WalkExecAllServiceInitial

/-! Bind the initial PATH state to the charged machine. Both stack
  adjustments preserve the eight-byte alignment used by the height store. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v : Registers} {m : RAM} {k : Scope}
  {lengths storage slots pos cursor pc p q sib width size depth leaf : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {rest pre node siblings : Bytes}
  {b : UInt8} {svc : Link.Services}

theorem BaseHandler.pathData
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (installed : InstalledServices e svc) (aligned : e.v 2 % 8 = 0)
    (stack : HashOp.Stack e.domain v pc)
    (header : PathHeader v m p pre.length q sib width size depth leaf)
    (low : 1 ≤ width) (high : width ≤ 8) (positive : 1 ≤ size) (bound : size ≤ 32)
    (limit : depth ≤ 127) (nodeLen : node.length = size)
    (siblingsLen : siblings.length = depth*size)
    (preBytes : SourceOp.Borrow e.domain m p pre)
    (preSafe : p+pre.length ≤ HashOp.base v ∨ v 2 ≤ p)
    (nodeBytes : SourceOp.Borrow e.domain m q node)
    (nodeSafe : q+node.length ≤ HashOp.base v ∨ v 2 ≤ q)
    (siblingBytes : SourceOp.Borrow e.domain m sib siblings)
    (siblingSafe : sib+siblings.length ≤ HashOp.base v ∨ v 2 ≤ sib ∨ siblings = []) :
    PathData e.domain svc v pc (readLE e.initial 8 (e.v 10+8)) m pre siblings p sib width size depth ∧
      PathCurrent e.domain v m m width size node := by
  let ptr := readLE e.initial 8 (e.v 10+8)
  have table := installed.table.current ready.kept
  have data := handler.machine abi ready.state.budget
  have field : readLE m 8 (v 10+8) = ptr := by
    rw [abi.machine]
    exact read_same _ _ fun i lo hi => ready.metadata.pointer i (.inl ⟨lo,hi⟩)
  have := abi.sp
  have := stack.top
  have frameAlign : HashOp.base v % 8 = 0 := by omega
  have safe : ptr+72 ≤ HashOp.base v ∨ v 2 ≤ ptr := by
    have start := (table.safe ptr (by omega)).1.stack
    have stop := (table.safe (ptr+71) (by omega)).1.stack
    omega
  exact ⟨⟨stack,low,high,positive,bound,limit,frameAlign,data.mapped,data.room,data.above,
    field,table.cryptoSlots,table.cryptoRoom,safe,table.user,table.digest,header.pre,header.preSize,
    header.levelPtr,header.levelLen,header.indexPtr,header.indexLen,preBytes,preSafe,
    header.siblings,siblingBytes,siblingSafe,siblingsLen⟩,
    ⟨PathSaved.refl _ _,Rounds.Counter.initial header.zero high,
      ⟨q,header.node,header.len,nodeBytes,by omega⟩,nodeLen⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
