import ExecTapCommit

/-! Publish the trimmed row and exact digest activity before transferring the result to the normal value writer. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}
  {row storage offset : Nat}
  {d : Ring}
  {id banks : Nat} {b : ReleaseDirectory.Bank}

open CSource.Charge WalkBatch WalkBatch.Preflight
variable {work : Work}

theorem Code.publish (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+182) w m)
    (live : Final domain v w pc m d count depth idx p xs)
    (meter : Meter domain v raw work) (above : v 2 ≤ d.row) (below : d.row+16 ≤ v 10)
    (short : depth ≤ 128) (small : count ≤ 520000) (cursor : idx < 520000)
    (ring : p+32 ≤ d.row+8 ∨ d.row+16 ≤ p)
    (counters : p+32 ≤ v 10+28 ∨ v 10+36 ≤ p) :
    ∃ t, Link.AtPC text domain s (fuel+15) (start+197) t (published v m d.row idx depth count) ∧
      Output domain v t pc (published v m d.row idx depth count) p xs := by
  have := meter.top
  have := meter.high
  have := live.stack.top
  have := live.node.size
  let a := trimmed m d.row idx depth count
  let x := readLE m 4 (v 10+28)
  let y := readLE m 4 (v 10+32)
  let t := activityRegs rv w x y 32
  let z := published v m d.row idx depth count
  have size : readLE a 8 (base v+160) = 32 :=
    (read_same _ _ (fun j lo hi => trimmed.keep (by omega))).trans live.node.width
  have inputs (k : Nat) : readLE m 4 (v 10+k) = readLE a 4 (v 10+k) :=
    (read_same _ _ (fun j lo hi => trimmed.keep (by omega))).symm
  have calls : rv.low (rv.plus (rv.signed 32 x) depth) = addCounter a (v 10+28) depth := by
    unfold x
    rw [inputs]
    exact addCounter.word _ _ _
  have total : rv.low (rv.plus (rv.signed 32 y) (rv.plus (rv.left depth 1) depth)) =
      addCounter a (v 10+32) (3*depth) := by
    unfold y
    rw [inputs,blocks short]
    exact addCounter.word _ _ _
  obtain ⟨first,remain⟩ := selected (depth := depth) cursor small
  have next : Link.AtPC text domain s (fuel+15) (start+197) t z := by
    apply hit.then_segment image (by decide)
    rw [code.activity,live.state,live.array,live.sp,
      show rv.plus d.row 8 = d.row+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus d.row 12 = d.row+12 from Nat.mod_eq_of_lt (by omega)]
    simp (disch := decide) only [meter.addr,live.stack.space.addr]
    refine Link.Reaches.load (meter.slot (by decide)) (Eq.refl x) ?_
    refine Link.Reaches.load (meter.slot (by decide)) (Eq.refl y) ?_
    rw [live.live,live.consumed,live.index,live.remain,live.levels,first,remain,calls,total]
    iterate 2 refine Link.Reaches.store rfl ?_
    refine Link.Reaches.load (live.stack.space.slot (by decide)) size ?_
    iterate 2 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have frame : Frame domain v t pc z := by
    unfold t activityRegs
    iterate 11 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame.keep (Preserved.refl _) (fun j lo hi => published.keep (by omega) (by omega))
  have fields (op : Alu) (r : Registers) (x y n : Nat) :
      let q := activityRegs op r x y n
      q 9 = r 9 ∧ q 8 = r 8 ∧ q 12 = r 12 ∧ q 13 = n := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨state,dst,value,len⟩ := fields rv w x y 32
  exact ⟨t,next,frame,state.trans live.state,dst.trans live.dst,value.trans live.value,
    len.trans live.node.size.symm,live.node.size,
    live.node.source.keep (fun j lo hi => published.keep (by omega) (by omega)),live.node.separate⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
