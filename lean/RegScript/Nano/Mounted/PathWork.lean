import RegScript.Nano.Path.Fold
import RegScript.Nano.Path.Source
import RegScript.Nano.Hashing.HashPosition
import RegScript.Nano.Payload.Cursor
import RegScript.Nano.Hashing.PublishHash

set_option maxRecDepth 8192
set_option maxHeartbeats 750000
namespace RegScript.NanoBase.MountedTrace
open WalkHashOps OperandFrame PresentedExecution CandidateProbe MeterViews ControlBranch
private abbrev cs := RawSpend.cells

def pathWork (s : PresentedFrame.Shape) (extra dst preLen idxLen aw n depth leaf siblingPos : Nat) : Plan (M s extra) :=
  let p := PresentedExecution.ports s cs extra
  let w := hashArea s extra
  let parent := preLen+2*aw+2*n
  let fee := hashCharge s extra (Compute.path parent depth leaf) (depth+leaf)
    (depth*Compute.blocks parent+leaf*Compute.blocks (parent-n))
  let start := if leaf=0 then Plan.action .skip else
    WalkHashOps.hash w n (parent-n) (WalkHashOps.address preLen idxLen aw 0 0 (rowByte node))
  (Plan.action (WalkBank.setWord p.cursor (siblingPos+depth*n))).seq
    (fee.seq (start.seq (levels p w (by decide) siblingPos preLen idxLen aw n depth dst)))

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.size PresentedScan.cap MeteredCall.Size StoreFrame.size RawSpend.cells ControlBranch.eval hashArea

/-- Advance over precisely the sibling tape, debit the original meter,
and publish the root produced by the optional leaf and all parent rounds. -/
theorem pathWalk (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra))
    (st : ReleaseMachine.State) (held : holds i refs os f st) (host : ReleaseMachine.Host) (auth : host.context.sha256=Hash.sha256)
    (dst : Nat) (pre idx xs : Bytes) (aw n depth leaf siblingPos : Nat) (preBound : pre.length≤520) (indexBound : idx.length≤520)
    (awBound : aw≤8) (sizeBound : n≤32) (depthBound : depth≤127) (leafBound : leaf≤1)
    (empty : st.code=[]) (limit : i.stream.length<2^64) (available : siblingPos+depth*n≤i.stream.length)
    (bytes : UlebSelect.Encoded (PresentedExecution.ports s cs extra).stream ((MountedSeed.scan s extra).get f) i.stream)
    (pref : Prefix (hashArea s extra) f pre) (index : valueOf ((data (hashArea s extra)).inside indexRow) f=idx)
    (nodeValue : valueOf ((data (hashArea s extra)).inside node) f=xs) (length : xs.length=n) :
    Option.Rel (holds i refs os) (eval (pathWork s extra dst pre.length idx.length aw n depth leaf siblingPos) f)
      (pathResult host dst pre aw n (VM.unsigned idx) depth leaf xs ((i.stream.drop siblingPos).take (depth*n))
        {st with stream:=i.stream.drop (siblingPos+depth*n)}) := by
  let p := PresentedExecution.ports s cs extra
  let w := hashArea s extra
  let cursor := p.cursor
  let end_ := siblingPos+depth*n
  let t := {st with stream:=i.stream.drop end_}
  let g := cursor.put f (fun j => end_.testBit j.val)
  let parent := pre.length+2*aw+2*n
  let fuel := Compute.path parent depth leaf
  let calls := depth+leaf
  let blocks := depth*Compute.blocks parent+leaf*Compute.blocks (parent-n)
  let charge := hashCharge s extra fuel calls blocks
  let nodeRow := (data w).inside node
  let dest := writeNode p w (by decide) dst
  let next := levels p w (by decide) siblingPos pre.length idx.length aw n depth dst
  let msg := pre++VM.bigEndian 0 aw++VM.bigEndian (VM.unsigned idx) aw++xs
  let seed := if leaf=0 then some xs else VM.hashN host.context n msg
  let sib := (i.stream.drop siblingPos).take (depth*n)
  let logical := seed.bind (fun x => (BaseMode.path host.context pre aw n 0 (VM.unsigned idx) depth x {stream:=sib}).map Prod.fst)
  let begin_ := if leaf=0 then (Plan.action .skip) else WalkHashOps.hash w n (parent-n) (WalkHashOps.address pre.length idx.length aw 0 0 (rowByte node))
  have srcFree : before p.source w := hashOutside s extra _ (PresentedWalk.scanned_extension s 64 cs (workspace extra))
  have cursorFree : before cursor w := hashOutside s extra _ (PresentedWalk.controlField_extension s 64 cs (workspace extra) 96 64 (by decide))
  have moved : holds i refs os g t := consumeTo i refs os f st held end_ available (by omega) (fun slot use => (regions.payload slot use).2.2)
  have relative (z : Frame (M s extra)) (same : w.get z=w.get f) (tape : p.source.get z=p.source.get f) :
      ∃ out root,logical=some root ∧ eval (begin_.seq next) z=eval dest out ∧
        valueOf nodeRow out=root ∧ root.length=n ∧ ∀ j,w.localPin j=none → out j=z j := by
    have view_ (r : Layout Width Data) : ((data w).inside r).get z=((data w).inside r).get f :=
      congrArg (fun a => r.get ((Product.left Data WalkSha.width).get a)) same
    have pre_ := keepPrefix pref (congrArg (fun a => buffer.get ((Product.left Data WalkSha.width).get a)) same)
    have encoded : UlebSelect.Encoded p.stream (p.source.get z) i.stream := by rw [tape];exact bytes
    unfold next levels
    exact fullFold p w srcFree host.context auth pre idx i.stream aw n siblingPos depth leaf dest sizeBound indexBound
      (by omega) z xs encoded pre_ ((congrArg (BankProgram.decodeRow 520) (view_ indexRow)).trans index)
      ((congrArg (BankProgram.decodeRow 520) (view_ node)).trans nodeValue) length available
  have retain {a} (port : Layout a (M s extra)) (free : before port cursor) : port.get g=port.get f :=
    funext fun j => by simp only [g,Layout.get,Layout.put,free j]
  have wg := retain w (before_symm _ _ cursorFree)
  have sg := retain p.source (PresentedWalk.scanned_controlField s 64 cs (workspace extra) 96 64 (by decide))
  obtain ⟨_,root,model,_,_,size,_⟩ := relative g wg sg
  have fin : pathResult host dst pre aw n (VM.unsigned idx) depth leaf xs sib t=finishHash dst root fuel calls blocks t := by
    unfold pathResult
    rw [←Option.bind_assoc]
    change (logical.bind _)=_
    rw [model];rfl
  rw [fin]
  have selected : eval (pathWork s extra dst pre.length idx.length aw n depth leaf siblingPos) f=
      (eval charge g).bind (eval (begin_.seq next)) := by
    simp only [pathWork,eval,WalkBank.setWord,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some]
    rfl
  rw [selected]
  have bound : fuel<2^32 := Nat.lt_of_le_of_lt (Compute.path_max preBound awBound sizeBound depthBound leafBound) (by decide)
  rw [show (eval charge g).bind (eval (begin_.seq next))=eval (charge.seq (begin_.seq next)) g by rw [eval]]
  apply publishHash i regions refs os g t moved empty dst fuel calls blocks bound root (by omega) (begin_.seq next)
  intro mid stable
  obtain ⟨out,v,chosen,ran,value,_,keep⟩ := relative mid ((hashRetained s extra stable).trans wg) ((MeterViews.scanned stable).trans sg)
  refine ⟨out,?_,value.trans (Option.some.inj (chosen.symm.trans model)),keep⟩
  unfold dest writeNode at ran
  have storeEq : p.store=MountedSeed.store s extra := by simp only [p,cs,PresentedExecution.ports,MountedSeed.store]
  rw [storeEq] at ran
  dsimp only [w] at ran
  exact ran

end RegScript.NanoBase.MountedTrace
