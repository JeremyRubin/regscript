import WalkAluLoads
import WalkExtendedReader

/-! Carry the machine, mode and destination through both reader calls. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

/-- Execution follows the same two calls as preflight. The complete
wire extent is known, and the original reader is left after both bytes. -/
theorem Reader.execution (r : Reader text start site byte) (h : Caller domain v pc p len)
    (step : AtHandler text domain s start pc v (fetched v p len b (x::y::bs)) m (handler b))
    (input : OperandReader (v 12) p len m (x::y::bs)) (run : v 11 = 0)
    (family : b.toNat / 16 = 8) :
    ∃ k u w a, u 1 = address (start+244) ∧ Nested layout domain v pc u m w a ∧
      w 18 = 0 ∧ w 9 = v 10 ∧ w 8 = b.toNat % 16 ∧
      OperandReader (v 12) p len a bs ∧
      readLE a 1 (w 2+39) = x.toNat ∧ readLE a 1 (w 2+38) = y.toNat ∧
      Link.AtPC text domain s k (site+20) w a := by
  obtain ⟨loop, ordinary, route⟩ : b ≠ 0x50 ∧ ¬ extended b ∧ handler b = 238 :=
    (show ∀ i : Fin 256, let a := UInt8.ofFin i
      a.toNat / 16 = 8 → a ≠ 0x50 ∧ ¬ extended a ∧ handler a = 238 by decide +kernel)
      b.toFin family
  obtain ⟨_, w, keep, frame, hit⟩ := step
  rw [route] at hit
  obtain ⟨mode, rd, _, dest, machine, _⟩ := keep.fields h loop ordinary
  have setup := r.code.args rv w
  rw [Replay.direct_call r.code.call] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  let u := put (args rv w) 1 (address (start+244))
  have live : Frame domain v pc u m := by
    unfold u args
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have ptr : u 11 = v 12 := by
    change rv.plus (w 12) 0 = _
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have flag : u 13 = v 11 := by
    change rv.plus (w 8) 0 = _
    rw [mode]; exact Nat.mod_eq_of_lt (h.fits 11)
  obtain ⟨_, t, n, ok, back, rest, scan, reader, dst, machine'⟩ :=
    r.openLeft h call live input (fun _ _ _ => rfl) ptr flag
  have test := r.code.leftOK t
  have one : t 10 = 1 := ok
  rw [if_neg (by omega)] at test
  obtain ⟨_, z, active, status, after, data, scan', dst', machine''⟩ :=
    r.openRight h (back.then_tail r.leaf.toImage (by decide) test) n
      (bs := y::bs) rest reader
  have last := r.code.rightOK z
  have success : z 10 = 1 := status
  rw [if_neg (by omega)] at last
  refine ⟨_, u, z, _, rfl, active, scan'.trans (scan.trans run), ?_, ?_, data,
    ?_, ?_, after.then_tail r.leaf.toImage (by decide) last⟩
  · rw [machine'', machine']
    change rv.plus (rv.plus (w 19) 0) 0 = _
    rw [machine]
    have id : rv.plus (v 10) 0 = v 10 := Nat.mod_eq_of_lt (h.fits 10)
    rw [id, id]
  · rw [dst', dst]
    change rv.plus (rv.plus (w 13) 0) 0 = _
    rw [dest, Extended.lo_eq]
    have id : rv.plus (b.toNat % 16) 0 = b.toNat % 16 := Nat.mod_eq_of_lt (by omega)
    rw [id, id]
  · have := h.reader
    have := h.top
    have := layout.top h
    have := layout.below h
    rw [active.sp]
    dsimp only [operandByteRAM, OperandReader.advance]
    rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ x.toNat_lt
  · rw [active.sp]
    exact read_store _ _ _ _ y.toNat_lt

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
