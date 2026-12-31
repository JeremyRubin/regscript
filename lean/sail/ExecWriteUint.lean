import ExecWriteUintLoop

/-! The last unshifted byte determines whether the requested
  representation was wide enough. Only exact encodings are passed
  to the writer. -/
namespace RegScript.RV64.SailProof.Uint

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s back : Cpu} {v w u : Registers} {m a r : RAM}
  {text : List Nat} {pc site writer fuel n width k : Nat} {xs : List UInt8} {ok : Bool}

private theorem overflowTest (positive : 1 ≤ width) :
    n >>> (8*(width-1)) ≥ 256 ↔ ¬ n < 256^width := by
  change 256 ≤ n >>> (8*(width-1)) ↔ _
  rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
    Nat.pow_mul, show 2^8 = 256 from rfl, ← Nat.pow_succ', Nat.succ_eq_add_one,
    Nat.sub_add_cancel positive,
    Nat.not_lt]

private theorem transfer (code : Code (loadLinked text 0) site writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+28) w m)
    (cur : Cursor domain v w pc m width)
    (value : SourceOp.Borrow domain m (v 2-16) (VM.bigEndian n width)) :
    ∃ u, Write text domain s v u pc writer (site+31) m (VM.bigEndian n width) := by
  have setup := hit.then_tail image (by decide) (code.args rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.target _)
  have held := (cur.toFrame.put 12 (rv.plus (w 2) 0) (by decide)).put 1 (address (site+31)) (by decide)
  have := cur.valid 2
  have ptr : rv.plus (w 2) 0 = v 2-16 := by
    rw [cur.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have size : w 13 = (VM.bigEndian n width).length := by simp [cur.size, VM.bigEndian]
  refine ⟨_, held, PolicyOp.Size.AtWord.fits call cur.valid ?_, rfl, cur.arg, cur.dst, ptr,
    size, value, _, call⟩
  intro i outside
  exact held.fixed i (by simp [volatile]; omega) (by omega) (by omega)

theorem Code.run (code : Code (loadLinked text 0) site writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site v m)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (mapped : Mapped domain 16 (v 2-16)) (room : 16 ≤ v 2)
    (value : v 12 = n) (size : v 13 = width) (big : v 14 = 0) (small : width ≤ 255) :
    if 1 ≤ width ∧ width ≤ 8 ∧ n < 256^width then
      ∃ a u, (∀ i, i < v 2-16 ∨ v 2 ≤ i → a i = m i) ∧
        Write text domain s v u pc writer (site+31) a (VM.bigEndian n width)
    else ∃ a, (∀ i, i < v 2-16 ∨ v 2 ≤ i → a i = m i) ∧
        PolicyOp.Answer text domain s v pc a false := by
  have first := code.start image hit fits link mapped room value size big small
  by_cases valid : 1 ≤ width ∧ width ≤ 8
  · rw [if_pos valid] at first
    obtain ⟨_, cur, number, dst, step⟩ := first
    obtain ⟨_, w, a, live, top, kept, span, done⟩ :=
      code.loop image step cur number dst valid.1 valid.2 (by rw [← value]; exact fits 12)
    have same (i : Nat) (away : i < v 2-16 ∨ v 2 ≤ i) : a i = m i :=
      (kept i away).trans (store_outside _ _ _ _ _ (by omega))
    let t := put w 12 (rv.plus 0 256)
    have after : Cursor domain v t pc a width :=
      ⟨live.toFrame.put 12 _ (by decide), live.arg, live.dst, live.size, live.big, live.buf, live.neg⟩
    have test := code.overflow rv w
    dsimp only at test
    rw [top, show put w 12 (rv.plus 0 256) 12 = 256 from rfl] at test
    by_cases good : n < 256^width
    · rw [if_neg (fun h => (overflowTest valid.1).mp h good)] at test
      rw [if_pos ⟨valid.1, valid.2, good⟩]
      obtain ⟨u, call⟩ := transfer code image (done.then_tail image (by decide) test) after span
      exact ⟨a, u, same, call⟩
    rw [if_pos ((overflowTest valid.1).mpr good)] at test
    rw [if_neg (fun h => good h.2.2)]
    have zero := (done.then_tail image (by decide) test).then_tail image (by decide) (code.zero rv t)
    exact ⟨a, same, (after.toFrame.put 10 _ (by decide)).finish code image zero rfl⟩
  rw [if_neg valid] at first
  rw [if_neg (fun h => valid ⟨h.1, h.2.1⟩)]
  exact ⟨m, fun _ _ => rfl, first⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Uint
