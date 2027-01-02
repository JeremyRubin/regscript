import ExecHashFrame
import ExecBaseByte

/-! Dispatch the reachable PATH and CHAIN arms to their first reader calls. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc fuel start byte site offset : Nat}

structure SelectCode (code : List Insn) (start byte : Nat) : Prop where
  chainTag : ∀ op w, runSegment code op 1 (start+18) w =
    if w 12 = w 11 then .tail (address (start+87)) w else .tail (address (start+19)) w
  pathTag : ∀ op w, runSegment code op 2 (start+19) w =
    let t := put w 10 (op.plus 0 7)
    if w 12 = t 10 then .tail (address (start+52)) t else .tail (address (start+21)) t
  pathByte : BaseOp.ByteCall code (start+52) 109 byte
  chainByte : BaseOp.ByteCall code (start+87) 96 byte

theorem Active.enterByte (active : Active domain v w pc m)
    (code : BaseOp.ByteCall (loadLinked text 0) site offset byte)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m)
    (inside : offset < 1240) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (site+4) ∧ u 10 = v 11 ∧
      u 11 = base v+offset ∧ u 19 = w 19 ∧ Link.AtPC text domain s n byte u m := by
  have setup := hit.then_tail image (by decide) (code.setup rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have := active.stack.top
  have := active.stack.fits 2
  have out : rv.plus (w 2) offset = base v+offset := by
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have rd : rv.plus (w 18) 0 = v 11 := by
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  refine ⟨_, _, ?_, rfl, rd, out, ?_, call⟩
  iterate 3 refine Active.put ?_ _ _ (by decide)
  · exact active
  · rfl

theorem SelectCode.chain (code : SelectCode (loadLinked text 0) start byte)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+18) w m)
    (active : Active domain v w pc m) (cmp : w 11 = 14) (op : w 12 = v 12)
    (kind : v 12 = 14) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+91) ∧
      u 10 = v 11 ∧ u 11 = base v+96 ∧ Link.AtPC text domain s n byte u m := by
  have tag := code.chainTag rv w
  rw [if_pos (op.trans (kind.trans cmp.symm))] at tag
  obtain ⟨n,u,live,link,rd,dst,_,next⟩ := active.enterByte code.chainByte image
    (hit.then_tail image (by decide) tag) (by decide)
  exact ⟨n,u,live,link,rd,dst,next⟩

theorem SelectCode.path (code : SelectCode (loadLinked text 0) start byte)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+18) w m)
    (active : Active domain v w pc m) (cmp : w 11 = 14) (op : w 12 = v 12)
    (kind : v 12 = 7) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+56) ∧
      u 10 = v 11 ∧ u 11 = base v+109 ∧
      Link.AtPC text domain s n byte u m := by
  have test := code.chainTag rv w
  rw [op, cmp, kind, if_neg (by decide)] at test
  have path := code.pathTag rv w
  dsimp only at path
  rw [op, kind, if_pos (by rfl)] at path
  obtain ⟨n,u,live,link,rd,dst,_,next⟩ :=
    (active.put 10 _ (by decide)).enterByte code.pathByte image
      ((hit.then_tail image (by decide) test).then_tail image (by decide) path) (by decide)
  exact ⟨n,u,live,link,rd,dst,next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
