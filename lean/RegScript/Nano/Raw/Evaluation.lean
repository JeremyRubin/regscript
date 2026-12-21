import RegScript.Nano.Original.Terminal
import RegScript.Nano.Mounted.Witness
import RegScript.Nano.Raw.Verifier

namespace RegScript.NanoBase.RawSpend
open PooledEntry

set_option maxRecDepth 8192

private theorem observedStart (first init execute : Body n) (p : FinalReceipt.Ports n) (f g : Frame n)
    (start : run (first.seq init) f=some g) :
    FinalReceipt.observe (run (FinalReceipt.close (first.seq (init.seq execute)) p) ((FinalReceipt.input _).put (fun _ => false) f))=
      ((run execute g).map (observation p)).getD CSource.ReleasePublic.zero := by
  rw [FinalReceipt.close_eq,Layout.get_put]
  change ((run first f).bind (fun x => (run init x).bind (run execute)) |>.map (observation p)).getD _=_
  change (run first f).bind (run init)=some g at start
  rw [←Option.bind_assoc,start,Option.bind_some]

/-- Use the authenticated scan to return an already determined receipt.
Ordinary code continues to execute the mounted scalar instruction plan. -/
private def evaluatedSpend (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :=
  match tx.inputs[idx.toNat]? with
  | none => CSource.ReleasePublic.zero
  | some i => if i.spent.script.length=34 then
      match terminal i.spent.script stream item control annex ticks with
      | some answer => answer
      | none => spend tx idx stream item control annex ticks
    else CSource.ReleasePublic.zero

private theorem evaluatedSpend_eq (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    spend tx idx stream item control annex ticks=evaluatedSpend tx idx stream item control annex ticks := by
  unfold evaluatedSpend
  cases picked : tx.inputs[idx.toNat]? with
  | none => unfold spend;rw [presented_eq];simp only [picked,bind,Option.bind_none,Option.getD_none]
  | some i =>
    dsimp only
    by_cases width : i.spent.script.length=34
    · rw [if_pos width]
      cases result : terminal i.spent.script stream item control annex ticks with
      | none => rfl
      | some answer =>
        let t := TransactionFields.shape tx
        let p := PresentedFrame.forWidth 34 stream item control annex
        let w := WalkTransaction.width+WalkCurve.width
        let ext := storage t w
        obtain ⟨g,started,scan,store⟩ := original tx idx stream item control annex ticks i picked width
        let eq : p=PresentedFrame.shape i.spent.script stream item control annex := congrArg
          (fun n => PresentedFrame.forWidth n stream item control annex) width.symm
        have scanInput : cast (congrArg (fun shape => Frame (PresentedScan.size shape)) eq) ((MountedSeed.scan p ext).get g)=
            PresentedScan.input i.spent.script stream item control annex ticks := by
          rw [show (MountedSeed.scan p ext).get g=_ from scan]
          exact actual i.spent.script stream item control annex 34 width ticks
        apply (observedStart _ _ _ _ _ _ started).trans
        exact terminal_eq i.spent.script stream item control annex ticks ext p eq _ g scanInput (fun id j => congrFun store _) answer result
    · rw [if_neg width];unfold spend;rw [presented_eq];simp [picked,guard,width,bind,failure]

/-- A terminal authentication or scan publishes its answer directly on
the original closed spend, independently of ordinary opcode execution. -/
theorem spend_of_terminal (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (i : Host.Input) (selected : tx.inputs[idx.toNat]?=some i)
    (width : i.spent.script.length=34) (ans : Observation)
    (done_ : terminal i.spent.script stream item control annex ticks=some ans) :
    spend tx idx stream item control annex ticks=ans := by
  rw [evaluatedSpend_eq];simp only [evaluatedSpend,selected,width,if_true,done_]

private def evaluated (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) : Observation :=
  match witness with
  | [stream,item,control] => evaluatedSpend tx idx stream item control none ticks
  | [stream,item,control,annex] => evaluatedSpend tx idx stream item control (some annex) ticks
  | _ => CSource.ReleasePublic.zero

@[csimp] theorem verify_evaluated : verify=evaluated := by
  funext tx idx w ticks
  rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,es⟩⟩⟩⟩⟩ <;> first | rfl | exact evaluatedSpend_eq ..

end RegScript.NanoBase.RawSpend
