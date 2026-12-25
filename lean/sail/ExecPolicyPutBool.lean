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
  room : 32 ≤ v 2
  stack : Mapped domain 32 (base v)
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ≠ 1 → w i = v i
  sp : w 2 = base v
  fits : ∀ i, w i < 2^64
  ret : w 1 = address (start+21)
  machine : w 10 = v 10
  dst : w 11 = v 11
  ptr : w 12 = base v+16
  len : w 13 = 8
  hit : ∃ n, Link.AtPC text domain s n writer w (saved v m bit)

theorem AtWriter.resume (call : AtWriter text domain s v pc start writer m w bit)
    (code : Code (loadLinked text 0) start writer) (image : Link.Image text)
    (result : Batch.CallResult text domain back w (start+21) r ok)
    (same : ∀ k, w 2 ≤ k → k < v 2 → r k = saved v m bit k) :
    Batch.CallResult text domain back v pc r ok := by
  obtain ⟨_, t, kept, status, done⟩ := result
  have sp := (kept 2 rfl).trans call.sp
  have top : base v+32 = v 2 := Nat.sub_add_cancel call.room
  have link : readLE r 8 (base v+24) = v 1 := by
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
    (hit : Link.AtPC text domain s fuel (start+5) w (spill v m))
    (sp : w 2 = base v) (top : v 2 < 2^64) (room : 32 ≤ v 2) (value : w 13 = bit.toNat) :
    Link.AtPC text domain s (fuel+11) (start+19) (args rv w) (saved v m bit) := by
  have bound : base v+32 = v 2 := Nat.sub_add_cancel room
  have offset (n : Nat) (small : n ≤ 23) : rv.plus (w 2) n = base v+n := by
    rw [sp]; exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.word, value, offset 16 (by decide), offset 17 (by decide), offset 18 (by decide),
    offset 19 (by decide), offset 20 (by decide), offset 21 (by decide), offset 22 (by decide),
    offset 23 (by decide), show rv.byte bit.toNat = bit.toNat by cases bit <;> rfl]
  iterate 8 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

theorem Code.call (code : Code (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start v m)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (room : 32 ≤ v 2) (stack : Mapped domain 32 (base v))
    (above : v 2 ≤ v 10) (high : v 10+360 ≤ 2^64) (mapped : Mapped domain 360 (v 10))
    (packed : readLE m 8 (v 10+352) ≠ 0) (value : v 12 = bit.toNat) :
    ∃ w, AtWriter text domain s v pc start writer m w bit := by
  let pool := readLE m 8 (v 10+352)
  let t := loaded rv v (base v) pool
  let u := put (args rv t) 1 (address (start+21))
  have top := fits 2
  have bound : base v+32 = v 2 := Nat.sub_add_cancel room
  have setup : Link.AtPC text domain s (fuel+5) (start+5) t (spill v m) := by
    apply hit.then_segment image (by decide)
    rw [code.enter]
    dsimp only
    rw [show rv.plus (v 2) (2^64-32) = base v by simp only [rv, add]; omega,
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega))
      (read_disjoint _ _ _ _ _ _ (by omega)) ?_
    rw [if_neg packed]
    exact Link.Reaches.tail _ _ _ _
  have field : t 13 = bit.toNat := (show rv.plus (v 12) 0 = v 12 from
    Nat.mod_eq_of_lt (fits 12)).trans value
  have span := code.pack image setup rfl top room field
  have ptr : u 12 = base v+16 := Nat.mod_eq_of_lt (by omega : base v + 16 < 2^64)
  have fixed (i : Nat) (a : i ≠ 1) (b : i ≠ 2) (c : i ≠ 12) (d : i ≠ 13) :
      u i = v i := by simp only [u, args, t, loaded, put, a, b, c, d, ↓reduceIte]
  refine ⟨u, link, fits 1, top, room, stack, ?_, rfl, ?_, rfl, rfl, rfl, ptr, rfl, fuel+5+11+2, ?_⟩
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
