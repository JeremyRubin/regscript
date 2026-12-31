import ExecExtensionWordRead
import ExecPolicyNumber

namespace RegScript.RV64.SailProof.ExtensionOp.Word

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

theorem State.after (state : State v w p len m a bs) (held : Preserved w t) :
    State v t p len m a bs := ⟨state.toLive.after held, state.current, state.scratch⟩

theorem Code.returned {ptr : Nat} (code : Code (loadLinked text 0) start byte source)
    (image : Link.Image text) (h : Input domain v pc p len m sel bs)
    (state : State v w p len m a bs) (out : w 12 = base v)
    (selector : readLE a 1 (base v+23) = sel.toNat)
    (back : SourceOp.Back text domain s w (start+17) 1 (SourceOp.output w ptr xs.length a))
    (borrow : SourceOp.Borrow domain (SourceOp.output w ptr xs.length a) ptr xs) :
    Result text domain s v pc p len m bs (ReleaseWords.numeric sel xs) := by
  obtain ⟨_, t, held, one, hit⟩ := back
  have branch := code.present t
  rw [one, if_neg (by decide)] at branch
  have next := hit.then_tail image (by decide) branch
  have := h.top
  have := h.spFits
  have := h.above
  have := h.below
  have := h.separate
  let z := SourceOp.output w ptr xs.length a
  have keep (k : Nat) (away : k < base v ∨ base v+16 ≤ k) : z k = a k :=
    SourceOp.output.keep (by rw [out]; exact away)
  have active : State v t p len m z bs :=
    ⟨state.toLive.keep held (fun k lo hi => keep k (by omega)),
      state.current.keep (fun k inside => keep k (by omega)),
      fun k lo hi => (keep k (by omega)).trans (state.scratch k lo hi)⟩
  have room := borrow.room
  obtain ⟨pt,size⟩ := SourceOp.output.fields (v := w) (m := a)
    (p := ptr) (len := xs.length) (by omega) (by omega)
  rw [out] at pt size
  have input : PolicyOp.Number.Input domain (t 2) 0 z ptr xs := by
    rw [active.sp]
    exact ⟨by omega, fun k lo hi => h.stack k (by omega) (by omega), pt, size, borrow⟩
  have result := code.number.convert image next (sel := sel)
    (by change t 2+23 < 2^64; rw [active.sp]; omega)
    (by
      change Mapped domain 1 (t 2+23)
      rw [active.sp]
      exact fun k lo hi => h.stack k (by omega) (by omega))
    (by
      change readLE z 1 (t 2+23) = sel.toNat
      rw [active.sp]
      exact (read_same _ _ (fun k lo hi => keep k (by omega))).trans selector)
    input
  cases eq : ReleaseWords.numeric sel xs with
  | none =>
    rw [eq] at result
    obtain ⟨_, u, saved, fail⟩ := result
    exact (active.after (saved.trans (.put_reg u 10 0 rfl))).failure code image
      (fail.then_tail image (by decide) (code.reject _)) h rfl
  | some x =>
    rw [eq] at result
    obtain ⟨_, u, saved, done⟩ := result
    exact (active.after (saved.trans (.put_reg u 10 x.toNat rfl))).success code image done h _ rfl

theorem Code.run (code : Code (loadLinked text 0) start byte source)
    (image : Link.Image text) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel start v m)
    (back : address (start+17) < 2^64) (input : Input domain v pc p len m sel bs)
    (resolve : Resolve text domain v m start source sel value) :
    Result text domain s v pc p len m bs (value.bind (ReleaseWords.numeric sel)) := by
  obtain ⟨n,w,a,ready,state,machine,selector⟩ := code.reader image leaf hit input
  have := input.top
  have := hit.fits 2 (by decide)
  have jump : Link.AtPC text domain s (n+3) (start+15) (select rv w sel.toNat) a := by
    apply ready.then_segment image (by decide)
    rw [code.request,state.sp,
      show rv.plus (base v) 23 = base v+23 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => input.stack k (by omega) (by omega))
      selector (Link.Reaches.tail _ _ _ _)
  let t := put (select rv w sel.toNat) 1 (address (start+17))
  have call : Link.AtPC text domain s (n+3+2) source t a :=
    jump.then_tail image (by decide) (Replay.direct_call code.call _)
  have out : t 12 = base v := by
    change rv.plus (w 2) 0 = base v
    rw [state.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have arg : t 10 = v 10 := by
    change rv.plus (w 9) 0 = v 10
    rw [machine]
    exact Nat.mod_eq_of_lt (hit.fits 10 (by decide))
  have abi : SourceOp.Args t (start+17) sel :=
    ⟨rfl,back,rfl,by rw [arg]; exact input.machine,by rw [out]; omega⟩
  have active : State v t p len m a bs := by
    refine ⟨⟨state.sp, state.out, ?_, state.stored⟩, state.current, state.scratch⟩
    intro i quiet sp other
    have one : i ≠ 1 := by rintro rfl; contradiction
    have ne (j : Nat) (ok : volatile j = true) : i ≠ j := by rintro rfl; simp [quiet] at ok
    simpa [t,select,put,one,ne 10 rfl,ne 11 rfl,ne 12 rfl] using state.fixed i quiet sp other
  have read := resolve state.scratch arg out abi call
  cases value with
  | none =>
    obtain ⟨_,u,held,zero,fail⟩ := read
    have branch := code.present u
    rw [if_pos zero] at branch
    exact (active.after held).failure code image (fail.then_tail image (by decide) branch) input zero
  | some xs =>
    obtain ⟨_,result,borrow,_⟩ := read
    exact code.returned image input active out selector result borrow

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Word
