import ExecShaResumeFinal

/-! The linked rs_sha256_resume helper implements continuation or finalization on every supplied saved state and segment list. A malformed state or an exhausted bit-length field returns zero and leaves the destination intact. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

theorem Code.emit (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (sha : Update.Code (loadLinked text 0) update) (ro : Constants domain base)
    (dst : Destination domain v) (flag : v 14 = finish.toNat) :
    Emit text domain v pc start sp base finish := by
  intro s w m st fuel hit live pending ok
  let t := modeRegs w finish.toNat
  have active : Live domain v t pc sp base m st := live.put 10 _ (by decide)
  have next : Link.AtPC text domain s (fuel+2)
      (if finish.toNat = 0 then start+268 else start+203) t m := by
    apply hit.then_segment image (by decide)
    rw [code.mode,live.ptr,live.stack.addr (by decide)]
    refine Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega))
      (live.params.final.trans flag) ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  cases finish
  · exact code.emitState image next active pending ok dst
  exact code.final image sha next active pending ok ro dst

theorem Code.run (code : Code (loadLinked text 0) start update)
    (sha : Update.Code (loadLinked text 0) update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (args : Args domain v pc m saved parts finish framed) :
    Answer text domain s v pc m (Sha.result saved parts finish framed) := by
  refine code.load image hit args ?_
  intro back t a sp ready cover frame params writes count pending state ok decoded
  rw [expected_eq decoded]
  exact code.startLoop image sha ready cover ⟨frame,params,writes,state⟩
    ⟨args.table,args.descriptors,args.separate,args.limit⟩ (count.trans args.count) pending
    args.frame ok args.constants (args.fits 16) (code.emit image sha args.constants
      ⟨args.output,args.space,args.above⟩ args.final)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
