import ExecPolicyPutBoolCode
import ExecPolicyPutBoolWord
import BatchInvokeGuard

/-! Call the ordinary writer on the stack word. Its Boolean status
  survives restoration of the put_bool frame for either destination. -/
namespace RegScript.RV64.SailProof.PolicyOp.PutBool

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu}
  {v w : Registers} {m r : RAM} {pc start writer fuel : Nat} {bit ok : Bool}

structure AtWriter (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start writer : Nat) (m : RAM) (w : Registers) (bit : Bool) : Prop where
  link : v 1 = address pc
  retFits : v 1 < 2^64
  top : v 2 < 2^64
  room : 16 ≤ v 2
  stack : Mapped domain 16 (base v)
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ≠ 1 → w i = v i
  sp : w 2 = base v
  fits : ∀ i, w i < 2^64
  ret : w 1 = address (start+14)
  machine : w 10 = v 10
  dst : w 11 = v 11
  ptr : w 12 = base v
  len : w 13 = 8
  hit : ∃ n, Link.AtPC text domain s n writer w (saved v m bit)

theorem AtWriter.resume (call : AtWriter text domain s v pc start writer m w bit)
    (code : Code (loadLinked text 0) start writer) (image : Link.Image text)
    (result : Batch.CallResult text domain back w (start+14) r ok)
    (same : ∀ k, w 2 ≤ k → k < v 2 → r k = saved v m bit k) :
    Batch.CallResult text domain back v pc r ok := by
  obtain ⟨_, t, kept, status, done⟩ := result
  have sp := (kept 2 rfl).trans call.sp
  have top : base v+16 = v 2 := Nat.sub_add_cancel call.room
  have link : readLE r 8 (base v+8) = v 1 := by
    have := call.sp
    refine (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans ?_
    exact saved.link call.retFits
  obtain ⟨_, fixed, value, endPC⟩ :=
    code.pop.run image done (sp ▸ top) call.top call.link (by decide) (by decide) (by decide)
      (fun i q n out => (kept i q).trans (call.fixed i q n (by simpa using out)))
      (by
        intro x member
        obtain rfl := List.mem_singleton.mp member
        rw [sp]
        exact ⟨by decide, fun k lo hi => call.stack k (by omega) (by omega), link⟩)
  exact ⟨_, _, fixed, value.trans status, endPC⟩

private theorem Code.pack (code : Code (loadLinked text 0) start writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+2) w (spill v m))
    (sp : w 2 = base v) (top : v 2 < 2^64) (room : 16 ≤ v 2) (value : w 12 = bit.toNat) :
    Link.AtPC text domain s (fuel+10) (start+12) (args rv w) (saved v m bit) := by
  have bound : base v+16 = v 2 := Nat.sub_add_cancel room
  have offset (n : Nat) (small : n ≤ 7) : rv.plus (w 2) n = base v+n := by
    rw [sp]; exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.word, value, offset 0 (by decide), offset 1 (by decide), offset 2 (by decide),
    offset 3 (by decide), offset 4 (by decide), offset 5 (by decide), offset 6 (by decide),
    offset 7 (by decide), show rv.byte bit.toNat = bit.toNat by cases bit <;> rfl]
  iterate 8 refine Link.Reaches.store rfl ?_
  cases bit <;> exact Link.Reaches.tail _ _ _ _

theorem Code.call (code : Code (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start v m)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (room : 16 ≤ v 2) (stack : Mapped domain 16 (base v))
    (value : v 12 = bit.toNat) :
    ∃ w, AtWriter text domain s v pc start writer m w bit := by
  let t := put v 2 (base v)
  let u := put (args rv t) 1 (address (start+14))
  have top := fits 2
  have bound : base v+16 = v 2 := Nat.sub_add_cancel room
  have setup : Link.AtPC text domain s (fuel+2) (start+2) t (spill v m) := by
    apply hit.then_segment image (by decide)
    rw [code.enter]
    dsimp only
    rw [show rv.plus (v 2) (2^64-16) = base v by simp only [rv, add]; omega,
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have span := code.pack image setup rfl top room value
  have ptr : u 12 = base v := Nat.mod_eq_of_lt (by omega : base v + 0 < 2^64)
  have fixed (i : Nat) (a : i ≠ 1) (b : i ≠ 2) (c : i ≠ 12) (d : i ≠ 13) :
      u i = v i := by simp only [u, args, t, put, a, b, c, d, ↓reduceIte]
  refine ⟨u, link, fits 1, top, room, stack, ?_, rfl, ?_, rfl, rfl, rfl, ptr, rfl, fuel+2+10+2, ?_⟩
  · intro i quiet sp ra
    simp [volatile] at quiet
    exact fixed i ra sp (by omega) (by omega)
  · intro i
    by_cases ra : i = 1
    · subst i; exact code.room
    by_cases sp : i = 2
    · subst i; exact (by omega : base v < 2^64)
    by_cases data : i = 12
    · subst i; rw [ptr]; omega
    by_cases size : i = 13
    · subst i; exact (by decide : 8 < 2^64)
    rw [fixed i ra sp data size]
    exact fits i
  exact span.then_tail image (by decide : 0 < 2) (Replay.direct_call code.target _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.PutBool
