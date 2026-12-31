import ExecShaState

/-! Feed the last round back into the original chaining state, then recover the byte count and buffer pointer. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}

def finishRegs (op : Alu) (w : Registers) (st : Words) (ctx len : Nat) :=
  commitRegs op w
    (op.signed 32 st.c.toNat) (op.signed 32 st.d.toNat) (op.signed 32 st.e.toNat)
    (op.signed 32 st.f.toNat) (op.signed 32 st.g.toNat) (op.signed 32 st.h.toNat)
    (ctx+32) len

private theorem finish_kept (op : Alu) (w : Registers) (st : Words) (ctx len : Nat) :
    Kept w (finishRegs op w st ctx len) := by
  unfold finishRegs commitRegs
  iterate 17 refine Kept.put ?_ _ _ (by decide)
  exact Kept.refl _

private theorem feed (x : UInt32) (y : Nat) :
    rv.low (rv.plus y (rv.signed 32 x.toNat)) = (ops.add x (word y)).toNat := by
  rw [word.low, word.plus, word.signed, word.ofWord, UInt32.add_comm]
  rfl

theorem Code.feedForward (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+163) w m) (frame : Space domain sp ctx)
    (saved : Spilled m sp initial) (stack : w 2 = sp) (context : w 18 = ctx)
    (b : w 11 = rv.signed 32 initial.b.toNat) (a : w 21 = rv.signed 32 initial.a.toNat)
    {len : Nat} (ptr : readLE m 8 (sp+8) = ctx+32) (count : readLE m 8 (sp+64) = len) :
    ∃ n t, Kept w t ∧ t 11 = len ∧ t 21 = ctx+32 ∧ t 24 = 64 ∧
      Link.AtPC text domain s n (start+27) t
        (writeState m ctx (accumulate initial (lastLanes w))) := by
  have := frame.above
  let t := finishRegs rv w initial ctx len
  let z := writeState m ctx (accumulate initial (lastLanes w))
  have ptr' : readLE z 8 (sp+8) = ctx+32 :=
    (read_same _ _ (fun j lo hi => writeState.keep _ _ _ (by omega))).trans ptr
  have count' : readLE z 8 (sp+64) = len :=
    (read_same _ _ (fun j lo hi => writeState.keep _ _ _ (by omega))).trans count
  refine ⟨fuel+26,t,finish_kept _ _ _ _ _,rfl,rfl,rfl,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.commit, stack, context, a, b]
  simp (disch := decide) only [frame.stackAddr, frame.ctxAddr]
  refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega)) saved.c ?_
  refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega)) saved.d ?_
  refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega)) saved.e ?_
  refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega)) saved.f ?_
  refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega)) saved.g ?_
  refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega)) saved.h ?_
  simp only [feed]
  iterate 8 refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega)) ptr' ?_
  refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega)) count' ?_
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
