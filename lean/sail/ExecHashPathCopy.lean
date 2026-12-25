import ExecHashPathDigestCode
import Link.ServiceCall

/-! After each digest, memcpy writes the requested prefix to the
  current node. The leaf arm also saves its address for the level loop. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc start site fuel table size : Nat} {leaf : Bool}
  {svc : Link.Services} {parts : List Bytes} {reply : Bytes}

private theorem pathBorrow (frame : Frame domain v w pc m)
    (bound : size ≤ 32) (src : SourceOp.Borrow domain m (base v+136) reply)
    (len : reply.length = 32) :
    SourceOp.Borrow domain (Link.moveBytes m (base v+32) (base v+136) size)
      (base v+32) (reply.take size) := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have count : (reply.take size).length = size := by
    rw [List.length_take,Nat.min_eq_left (by omega)]
  refine ⟨by rw [count]; omega,fun i lo hi => frame.stack.mapped i (by omega) (by omega),?_⟩
  intro i b found
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  rw [count] at inside
  rw [List.getElem?_take,if_pos inside] at found
  rw [readLE,Link.moveBytes.read _ inside]
  exact src.bytes i b found

private theorem pathCopyFields (op : Alu) (w : Registers) (leaf : Bool) (ret : Nat) :
    let t := put (pathCopyArgs op w leaf) 1 ret
    t 10 = op.plus (w 2) 32 ∧ t 11 = op.plus (w 2) 136 ∧ t 12 = op.plus (w 18) 0 ∧
    t 22 = (if leaf then op.plus (w 2) 32 else w 22) ∧
    ∀ i, i ≠ 1 → i ≠ 22 → volatile i = false → t i = w i := by
  cases leaf <;> refine ⟨rfl,rfl,rfl,rfl,?_⟩ <;> intro i ne other quiet
  all_goals
    have x : i ≠ 10 := by rintro rfl; contradiction
    have y : i ≠ 11 := by rintro rfl; contradiction
    have z : i ≠ 12 := by rintro rfl; contradiction
    simp [pathCopyArgs,put,ne,other,x,y,z]

theorem PathDigestArm.copyStep (code : PathDigestArm (loadLinked text 0) start site leaf)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+10) w m)
    (frame : Frame domain v w pc m) (width : w 18 = size) (bound : size ≤ 32)
    (src : SourceOp.Borrow domain m (base v+136) reply) (len : reply.length = 32) :
    let a := Link.moveBytes m (base v+32) (base v+136) size
    Link.ThroughMemory text domain (fun back => ∃ t, Frame domain v t pc a ∧
      (∀ i, i ≠ 1 → i ≠ 22 → volatile i = false → t i = w i) ∧
      t 22 = (if leaf then base v+32 else w 22) ∧
      SourceOp.Borrow domain a (base v+32) (reply.take size) ∧
      Ready back t (ptr (site+10+(if leaf then 4 else 3)+2)) ∧ Covers back a domain) s := by
  have := frame.stack.top
  have := frame.stack.fits 2
  let ret := site+10+(if leaf then 4 else 3)+2
  let u := put (pathCopyArgs rv w leaf) 1 (address ret)
  have setup := hit.then_tail image (by cases leaf <;> decide) (code.setup rv w)
  have call : Link.AtPC text domain s (fuel+(if leaf then 4 else 3)+2) 49152 u m :=
    setup.then_tail image (by decide) (Replay.direct_call code.copy _)
  have live : Frame domain v u pc m := by
    unfold u pathCopyArgs
    cases leaf <;> dsimp only [Bool.false_eq_true,↓reduceIte]
    · iterate 4 refine Frame.put ?_ _ _ (by decide)
      exact frame
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact frame
  obtain ⟨dst,fromPtr,count,current,fixed⟩ := pathCopyFields rv w leaf (address ret)
  have low : rv.plus (w 2) 32 = base v+32 := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  rw [low] at dst current
  rw [frame.sp,show rv.plus (base v) 136 = base v+136 from Nat.mod_eq_of_lt (by omega)] at fromPtr
  rw [width,show rv.plus size 0 = size from Nat.mod_eq_of_lt (by omega)] at count
  have abi : Link.CopyCall domain u ret := by
    unfold u
    refine ⟨⟨rfl,by omega,fun i lo hi => frame.stack.mapped i (by omega) (by omega),
      by omega,fun i lo hi => src.mapped i (by omega) (by omega)⟩,by omega⟩
  refine .copy call abi ?_
  intro back t ready cover held
  unfold u at cover
  rw [dst,fromPtr,count] at cover
  exact .done ⟨t,live.resume held (fun i lo hi => if_neg (by omega)),
    fun i ne other quiet => (held i ne quiet).trans (fixed i ne other quiet),
    (held 22 (by decide) rfl).trans current,pathBorrow frame bound src len,ready,cover⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
