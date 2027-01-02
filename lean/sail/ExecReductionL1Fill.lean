import ExecReductionL1Run
import Link.Memory

/-! The broadcast path calls the linked memset once. Validate its
    arguments and continue for every ABI-preserving return that
    fills the sixteen-byte buffer, without assuming a return value. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc start fuel p q : Nat}
  {flags pivot : UInt8} {xs ys : List UInt8}

def Result (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc start : Nat)
    (m : RAM) (flags : UInt8) (total : Nat) (back : Cpu) :=
  ∃ a, (∀ j, j < base v+528 ∨ base v+544 ≤ j → a j = m j) ∧
    Done text domain back v pc start a flags total

private theorem repeated (active : Writer domain v w pc m)
    (mapped : Mapped domain 1648 (base v)) (b : UInt8) :
    SourceOp.Borrow domain (Link.fillBytes m (base v+528) b.toNat 16)
      (base v+528) (List.replicate 16 b) := by
  have := active.stack.top
  have := active.stack.fits 2
  refine ⟨by rw [List.length_replicate]; omega, ?_, ?_⟩
  · rw [List.length_replicate]
    exact fun i lo hi => mapped i (by omega) (by omega)
  intro i x found
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.length_replicate] at inside
  rw [readLE, Link.fillBytes, if_pos (by omega), List.getElem_replicate]
  simp [readLE]

private theorem broadcast (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+423) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (saved : readLE m 1 (base v+1558) = flags.toNat)
    (left : SourceOp.Borrow domain m (w 18) xs)
    (apart : w 18+xs.length ≤ base v ∨ v 2 ≤ w 18)
    (zero : w 13 = 0) (byte : w 11 = pivot.toNat)
    (size : w 14 = xs.length) (small : xs.length ≤ 520) :
    Link.ThroughMemory text domain (Result text domain v pc start m flags
      ((xs.zip (List.replicate xs.length pivot)).foldl (ReleaseReduction.step .l1) 0)) s := by
  have := active.stack.top
  have := active.stack.fits 2
  let u := put (fillArgs rv w) 1 (address (start+430))
  have args := hit.then_tail image (by decide) (code.fill rv w)
  have call : Link.AtPC text domain s (fuel+5+2) 49153 u m :=
    args.then_tail image (by decide) (Replay.direct_call code.call _)
  have held : Writer domain v u pc m := by
    refine ⟨?_, active.machine, active.dest⟩
    unfold u fillArgs
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have ptrEq : rv.plus (w 2) 528 = base v+528 := by
    rw [active.sp]; exact Nat.mod_eq_of_lt (by omega)
  have target : u 10 = base v+528 := ptrEq
  have b : u 11 = pivot.toNat := byte
  have n : u 12 = 16 := rfl
  have abi : Link.FillCall domain u (start+430) :=
    ⟨rfl, by omega, fun j lo hi => mapped j (by omega) (by omega)⟩
  refine .fill call abi ?_
  intro back t ready cover regs
  rw [target, b, n] at cover
  let a := Link.fillBytes m (base v+528) pivot.toNat 16
  have keep (j : Nat) (away : j < base v+528 ∨ base v+544 ≤ j) : a j = m j := if_neg (by omega)
  have frame : Frame domain v t pc a := by
    apply (held.toFrame.put 1 (t 1) (by decide)).keep _ (fun j lo _ => keep j (by omega))
    intro j quiet
    by_cases eq : j = 1
    · subst j; rfl
    exact (regs j eq quiet).trans (if_neg eq).symm
  let r := restored rv t
  have recover : Link.AtPC text domain back 2 (start+432) r a := by
    apply image.segment (by decide) ready cover
    rw [code.recover]
    exact .tail _ _ _ _
  have live : Writer domain v r pc a :=
    ⟨(frame.put 14 _ (by decide)).put 13 _ (by decide),
      (regs 8 (by decide) rfl).trans held.machine, (regs 9 (by decide) rfl).trans held.dest⟩
  have input : r 18 = w 18 := regs 18 (by decide) rfl
  have scalar : r 13 = 0 := by
    change rv.plus (t 20) 0 = _
    rw [regs 20 (by decide) rfl, show u 20 = rv.plus (w 13) 0 from rfl, zero]
    rfl
  have len : r 14 = xs.length := by
    change rv.plus (t 21) 0 = _
    rw [regs 21 (by decide) rfl, show u 21 = rv.plus (w 14) 0 from rfl, size,
      show rv.plus xs.length 0 = xs.length from Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have dst : r 19 = base v+528 := (regs 19 (by decide) rfl).trans ptrEq
  have right : Input domain a (r 19) (stride (r 13)) (List.replicate xs.length pivot) := by
    rw [dst, scalar]
    exact .inr ⟨rfl, pivot, by rw [List.length_replicate], repeated active mapped pivot⟩
  refine .done ⟨a, keep, code.fold (fuel := 2+2) image
    (fun segment => recover.then_tail image (by decide) segment) live mapped ?_ ?_ right len
    List.length_replicate small⟩
  · exact (read_same _ _ (fun j lo hi => keep j (by omega))).trans saved
  rw [input]
  exact left.keep (fun j lo hi => keep j (by omega))

theorem L1Code.run (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+421) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (saved : readLE m 1 (base v+1558) = flags.toNat)
    (first : w 18 = p) (second : w 13 = q) (size : w 14 = xs.length)
    (left : SourceOp.Borrow domain m p xs) (apart : p+xs.length ≤ base v ∨ v 2 ≤ p)
    (right : (∃ pivot : UInt8, q = 0 ∧ ys = List.replicate xs.length pivot ∧ w 11 = pivot.toNat) ∨
      (q ≠ 0 ∧ SourceOp.Borrow domain m q ys ∧ ys.length = xs.length))
    (small : xs.length ≤ 520) :
    Link.ThroughMemory text domain (Result text domain v pc start m flags
      ((xs.zip ys).foldl (ReleaseReduction.step .l1) 0)) s := by
  subst p q
  let t := put w 19 (rv.plus (w 13) 0)
  have live : Writer domain v t pc m :=
    ⟨active.toFrame.put 19 _ (by decide), active.machine, active.dest⟩
  have choose := code.choose rv w
  dsimp only at choose
  rcases right with ⟨pivot, zero, rfl, byte⟩ | ⟨nz, other, len⟩
  · rw [if_neg (fun h => h zero)] at choose
    exact broadcast code image (hit.then_tail image (by decide) choose) live mapped
      saved left apart zero byte size small
  rw [if_pos nz] at choose
  have entered := hit.then_tail image (by decide) choose
  have := other.room
  have right : Input domain m (t 19) (stride (t 13)) ys := by
    have dst : t 19 = w 13 := Nat.mod_eq_of_lt (by change w 13+0 < _; omega)
    rw [dst]
    exact .inl ⟨if_neg nz, other⟩
  exact .done ⟨m, fun _ _ => rfl, code.fold (fuel := fuel+2+2) image
    (fun segment => entered.then_tail image (by decide) segment) live mapped saved left right
    size len small⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
