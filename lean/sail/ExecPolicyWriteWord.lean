import ExecPolicyWriteWordCode
import ExecPolicyWriteWordBytes
import BatchInvokeGuard

/-! The writer borrows the low eight bytes of the write_word frame.
  Its only spill above the word is the link to its own caller. -/
namespace RegScript.RV64.SailProof.PolicyOp.WriteWord

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu}
  {v w : Registers} {m r : RAM} {pc start writer fuel n : Nat} {ok : Bool}

def writerRegs (v : Registers) (start : Nat) :=
  put (args rv (digits rv v (base v))) 1 (address (start+21))

private theorem writerRegs.kept {i : Nat}
    (link : i ≠ 1) (sp : i ≠ 2) (temp : i ≠ 5) (arg : i < 12 ∨ 17 < i) :
    writerRegs v start i = v i := by
  unfold writerRegs args digits
  simp only [put, link, sp, temp, ↓reduceIte]
  repeat' first | rfl | rw [if_neg (by omega)]

theorem Code.call (code : Code (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start v m)
    (fits : ∀ i, v i < 2^64) (room : 16 ≤ v 2) (value : v 12 = n) :
    Link.AtPC text domain s (fuel+8+11+2) writer (writerRegs v start) (saved v m n) := by
  have top := fits 2
  have bound : base v+16 = v 2 := Nat.sub_add_cancel room
  let t := digits rv v (base v)
  have setup : Link.AtPC text domain s (fuel+8) (start+8) t (spill v m) := by
    apply hit.then_segment image (by decide)
    rw [code.enter]
    dsimp only
    rw [show rv.plus (v 2) (2^64-16) = base v by simp only [rv, add]; omega,
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have offset (i : Nat) (small : i ≤ 7) : rv.plus (t 2) i = base v + i :=
    Nat.mod_eq_of_lt (by omega : base v + i < 2^64)
  have step : Link.AtPC text domain s (fuel+8+11) (start+19) (args rv t) (saved v m n) := by
    apply setup.then_segment image (by decide)
    rw [code.word, offset 0 (by decide), offset 1 (by decide), offset 2 (by decide),
      offset 3 (by decide), offset 4 (by decide), offset 5 (by decide), offset 6 (by decide),
      offset 7 (by decide), ← value]
    iterate 8 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  exact step.then_tail image (by decide) (Replay.direct_call code.target _)

theorem writerRegs.fits (fits : ∀ i, v i < 2^64)
    (hit : Link.AtPC text domain s fuel writer (writerRegs v start) m) :
    ∀ i, writerRegs v start i < 2^64 := by
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
    change word.toNat = writerRegs v start (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  rw [writerRegs.kept (by omega) (by omega) (by omega) (by omega)]
  exact fits i

theorem Code.resume (code : Code (loadLinked text 0) start writer) (image : Link.Image text)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (room : 16 ≤ v 2) (stack : Mapped domain 16 (base v))
    (result : Batch.CallResult text domain back (writerRegs v start) (start+21) r ok)
    (same : ∀ k, base v ≤ k → k < v 2 → r k = saved v m n k) :
    Batch.CallResult text domain back v pc r ok := by
  obtain ⟨_, t, kept, status, done⟩ := result
  have sp : t 2 = base v := kept 2 rfl
  have top : base v+16 = v 2 := Nat.sub_add_cancel room
  have ra : readLE r 8 (base v+8) = v 1 :=
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans (saved.link (fits 1))
  have fixed (i : Nat) (q : volatile i = false) (sp : i ≠ 2) (out : i ∉ [(1,8)].map Prod.fst) :
      t i = v i := by
    rw [kept i q]
    simp [volatile] at q
    exact writerRegs.kept (by simpa using out) sp (by omega) (by omega)
  obtain ⟨_, held, value, endPC⟩ :=
    code.pop.run image done (sp ▸ top) (fits 2) link (by decide) (by decide) (by decide) fixed
      (by
        intro x member
        obtain rfl := List.mem_singleton.mp member
        rw [sp]
        exact ⟨by decide, fun k lo hi => stack k (by omega) (by omega), ra⟩)
  exact ⟨_, _, held, value.trans status, endPC⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.WriteWord
