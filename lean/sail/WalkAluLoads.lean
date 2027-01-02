import WalkAlu

/-! Scan and execution use the same two scratch cells below the saved registers. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

theorem Reader.openLeft (r : Reader text start site byte) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel site u a) (frame : Frame domain v pc u a)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : u 11 = v 12) (mode : u 13 = v 11) :
    let z := operandByteRAM (v 12) (layout.bottom v+39) len bs (layout.saved v u a)
    ∃ k t, Nested layout domain v pc u m t z ∧ t 10 = (if bs.head?.isSome then 1 else 0) ∧
      Link.AtPC text domain s k (site+14) t z ∧ OperandReader (v 12) p len z bs.tail ∧
      t 18 = v 11 ∧ t 19 = v 12 ∧ t 8 = rv.plus (u 12) 0 ∧ t 9 = rv.plus (u 10) 0 := by
  dsimp only
  obtain ⟨n, data, next⟩ := layout.push r.code.push r.leaf.toImage hit frame h same input
  let w := put u 2 (layout.bottom v)
  have setup := r.code.first rv w
  rw [Replay.direct_call r.code.left] at setup
  have call := next.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (first rv w) 1 (address (site+14)))
      (layout.saved v u a) := by
    unfold first
    iterate 7 refine Nested.write ?_ _ _ (by decide)
    exact n
  have reader : rv.plus (w 11) 0 = v 12 := by
    change rv.plus (u 11) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have ptr : rv.plus (rv.plus (w 11) 0) 0 = v 12 := by
    rw [reader]; exact Nat.mod_eq_of_lt (h.fits 12)
  have flag : rv.plus (w 13) 0 = v 11 := by
    change rv.plus (u 13) 0 = v 11
    rw [mode]; exact Nat.mod_eq_of_lt (h.fits 11)
  have dest : rv.plus (layout.bottom v) 39 = layout.bottom v+39 := by
    have := layout.top h
    have := h.top
    have := h.fits 2
    have : layout.size = 80 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, abi, live, status, back, rest⟩ := args.byte r.leaf call (next := site+14)
    rfl ptr dest (layout.inner h (by decide) (by decide)) h data
  exact ⟨_, t, live, status, back, rest, (abi 18 rfl).trans flag,
    (abi 19 rfl).trans reader, abi 8 rfl, abi 9 rfl⟩

theorem Reader.openRight (r : Reader text start site byte) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+15) w a)
    (n : Nested layout domain v pc u m w a) (input : OperandReader (v 12) p len a bs)
    (rd : w 19 = v 12) :
    let z := operandByteRAM (v 12) (layout.bottom v+38) len bs a
    ∃ k t, Nested layout domain v pc u m t z ∧ t 10 = (if bs.head?.isSome then 1 else 0) ∧
      Link.AtPC text domain s k (site+19) t z ∧ OperandReader (v 12) p len z bs.tail ∧
      t 18 = w 18 ∧ t 8 = w 8 ∧ t 9 = w 9 := by
  dsimp only
  have setup := r.code.second rv w
  rw [Replay.direct_call r.code.right] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (second rv w) 1 (address (site+19))) a := by
    unfold second
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have ptr : rv.plus (w 19) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have := layout.top h
  have := layout.below h
  have := h.reader
  have := h.top
  have := h.fits 2
  have : layout.size = 80 := rfl
  have dest : rv.plus (w 2) 38 = layout.bottom v+38 := by
    rw [n.sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, abi, live, status, back, rest⟩ := args.byte r.leaf call (next := site+19)
    rfl ptr dest (layout.inner h (by decide) (by decide)) h input
  exact ⟨_, t, live, status, back, rest, abi 18 rfl, abi 8 rfl, abi 9 rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
