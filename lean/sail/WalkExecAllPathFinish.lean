import WalkExecAllPathDone
import WalkExecAllPathData
import WalkExecAllPathModel
import ExecHashPathRun
import ExecHashPathLeaf

/-! PATH writes its original node only if both the leaf and the traversal
  were skipped. Otherwise the source is the last truncated digest. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

variable {svc : Link.Services} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {table p q sib width size depth leaf index : Nat} {pre node siblings : Bytes}
structure PathCode (code : List Insn) (start writer : Nat) : Prop where
  layout : HashOp.Layout code start
  init : PathStartCode code start
  address : PathAddressCode code start
  digest : PathDigestCode code start
  loop : PathLoopCode code start
  result : PathReturnCode code start
  vector : VectorCallCode code start writer
  store : HashOp.WriteCode code start

theorem pathScratch (saved : PathSaved v a m) : PathScratch v a m :=
  fun j away => saved j (by omega) (by omega) (by omega) (by omega)

def pathWrite (b : UInt8) (st : State) (depth leaf blocks : Nat) (xs : Bytes) :=
  writeValue {st with
    hashCalls := st.hashCalls+(depth+leaf),
    hashBlocks := st.hashBlocks+blocks} b xs

theorem pathOutput.rows (ctx : VM.Context) (b : UInt8) (pre : Bytes)
    (width size index depth leaf : Nat) (node siblings : Bytes) (st : State)
    (bound : size ≤ 32) (len : siblings.length = depth*size) :
    pathOutput ctx b pre width size index depth leaf node siblings st =
      (pathLeaf ctx pre width size index leaf node).bind fun initial =>
      (pathRows ctx pre width size 0 index depth initial siblings).bind
        (pathWrite b st depth leaf (pathBlocks (pre.length+2*width+2*size) size depth leaf)) := by
  unfold pathOutput
  cases pathLeaf ctx pre width size index leaf node with
  | none => rfl
  | some initial =>
    simp only [Option.bind_some, pathLevels_rows _ _ _ _ _ _ _ _ _ (by omega) len]
    cases pathRows ctx pre width size 0 index depth initial siblings <;> rfl

theorem BaseHandler.pathFinish
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : PathCode (loadLinked e.text 0) start writer)
    (write : StepWriter e lengths storage writer)
    (caller : SliceCaller e v pc b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (data : PathData e.domain svc v pc table m pre siblings p sib width size depth)
    (header : PathHeader v m p pre.length q sib width size depth leaf)
    (current : PathCurrent e.domain v m m width size node)
    (live : PathLive e.domain v w pc m index width size depth)
    (dst : w 11 = HashOp.base v+64)
    (hit : Link.AtPC e.text e.domain s fuel (if leaf = 0 then start+416 else start+475) w m)
    (fits : index < 2^64) (single : leaf ≤ 1) (source : ∀ u, WriterSource e u q node) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (pathOutput svc.context b pre width size index depth leaf node siblings st)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have image := handler.move.image
  have run := code.init.runLeaf code.layout code.address code.digest code.loop image data
    header current live dst hit fits single
  rw [pathOutput.rows _ _ _ _ _ _ _ _ _ _ _ data.bound data.length]
  unfold pathLeaf
  refine run.bind ?_
  intro back entered
  cases first : (if leaf = 0 then some node else VM.hashN svc.context size
      [pre,VM.bigEndian 0 width,VM.bigEndian index width,node].flatten) with
  | none =>
    rw [first] at entered
    obtain ⟨_,same,answer⟩ := entered
    exact .done (handler.pathFailed caller ready (pathScratch same) answer)
  | some initial =>
    rw [first] at entered
    rw [Option.bind_some]
    obtain ⟨a,t,n,cur,active,original,step⟩ := entered
    have counts {z : RAM} (same : PathSaved v z m) :
        readLE z 8 (HashOp.base v+16) = leaf ∧ readLE z 8 (HashOp.base v+24) =
          pathBlocks (pre.length+2*width+2*size) size depth leaf := by
      refine ⟨(read_same _ _ ?_).trans header.leafWord, (read_same _ _ ?_).trans header.blocks⟩
      all_goals exact fun i lo hi => same i (by omega) (by omega) (by omega) (by omega)
    by_cases empty : depth = 0
    · rw [if_pos empty] at step
      obtain ⟨ptr,addr,len,value,_⟩ := cur.node
      obtain ⟨l,bk⟩ := counts cur.saved
      have rows : pathRows svc.context pre width size 0 index depth initial siblings =
          some initial := by rw [empty,pathRows]
      rw [rows, Option.bind_some]
      refine handler.pathDone code.layout code.result code.vector code.store write caller abi
        ready (pathScratch cur.saved) active.toFrame active.machine active.dst active.levels
        l bk (.inl ⟨step, addr, len.trans cur.len.symm⟩) data.limit single value
        (by rw [cur.len]; exact data.bound) ?_
      rcases original with ⟨skipped,rfl⟩ | localPtr
      · rw [if_pos skipped] at first
        cases first
        have eq : ptr = q := addr.symm.trans header.node
        rw [eq]
        exact .inr ⟨by omega, by simp [pathBlocks,empty,skipped], source⟩
      exact .inl (addr.symm.trans localPtr)
    rw [if_neg empty] at step
    have levels := code.loop.levels code.layout code.address code.digest image step active
      data cur fits (by omega)
    refine levels.bind ?_
    intro result finished
    cases rows : pathRows svc.context pre width size 0 index depth initial siblings with
    | none =>
      rw [rows] at finished
      obtain ⟨_,same,answer⟩ := finished
      exact .done (handler.pathFailed caller ready (pathScratch same) answer)
    | some xs =>
      rw [rows] at finished
      obtain ⟨_,_,same,frame,mac,dest,levels,ptr,len,sizeOf,value,done⟩ := finished
      obtain ⟨l,bk⟩ := counts same
      exact handler.pathDone code.layout code.result code.vector code.store write caller abi
        ready (pathScratch same) frame mac dest levels l bk
        (.inr ⟨done,ptr,len.trans sizeOf.symm⟩) data.limit single value
        (by rw [sizeOf]; exact data.bound) (.inl rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
