import VerifierFetch
import Link.Effects

/-! After the optional annex, verify_input checks the control length
and the leaf version with its low bit set. -/
namespace RegScript.RV64.SailProof

open Verifier

noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem depthCode (v : Registers) :
    runSegment code rv 4 284 v =
      let w := put (put (put v 13 4096) 13 4097) 17 0
      if 4097 < v 14 then .tail (address 373) w else .tail (address 288) w := by
  rfl

theorem control_depth {s : Cpu} {domain : Nat → Prop} {v : Registers} {m : RAM} {fuel : Nat}
    (hit : Link.AtPC text domain s fuel 284 v m) :
    Link.AtPC text domain s (fuel+4) (if v 14 ≤ 4097 then 288 else 373)
      (put (put (put v 13 4096) 13 4097) 17 0) m := by
  apply hit.then_segment verifier_image (by decide)
  rw [← Verifier.code, depthCode]
  dsimp only
  by_cases h : v 14 ≤ 4097
  · rw [if_neg (by omega), if_pos h]
    exact Link.Reaches.tail _ _ _ _
  · rw [if_pos (by omega), if_neg h]
    exact Link.Reaches.tail _ _ _ _

private theorem widthCode (v : Registers) :
    runSegment code rv 3 288 v =
      let w := put (put v 13 (rv.mask (v 14) 31)) 30 1
      if rv.mask (v 14) 31 ≠ 1 then .tail (address 373) w else .tail (address 291) w := by
  rfl

theorem control_width {s : Cpu} {domain : Nat → Prop} {v : Registers} {m : RAM} {fuel : Nat}
    (hit : Link.AtPC text domain s fuel 288 v m) :
    Link.AtPC text domain s (fuel+3) (if v 14 % 32 = 1 then 291 else 373)
      (put (put v 13 (v 14 % 32)) 30 1) m := by
  apply hit.then_segment verifier_image (by decide)
  rw [← Verifier.code, widthCode, show rv.mask (v 14) 31 = v 14 % 32 from
    Nat.and_two_pow_sub_one_eq_mod _ 5]
  dsimp only
  by_cases h : v 14 % 32 = 1
  · rw [if_neg (by omega), if_pos h]
    exact Link.Reaches.tail _ _ _ _
  · rw [if_pos h, if_neg h]
    exact Link.Reaches.tail _ _ _ _

private theorem controlCode (v : Registers) :
    runSegment code rv 3 291 v =
      .read 1 (rv.plus (v 5) 0) fun header =>
        let w := put (put v 13 header) 17 0xdb
        if header ≠ 0xdb then .tail (address 372) w else .tail (address 294) w := by
  rfl

/-- The first byte alone selects the normal path or the failure
epilogue. Neither path mutates RAM before this decision. -/
theorem control_version {s : Cpu} {domain : Nat → Prop} {v : Registers}
    {m : RAM} {fuel header : Nat} (hit : Link.AtPC text domain s fuel 291 v m)
    (fits : v 5 < 2^64) (mapped : Mapped domain 1 (v 5)) (byte : readLE m 1 (v 5) = header) :
    Link.AtPC text domain s (fuel+3) (if header = 0xdb then 294 else 372)
      (put (put v 13 header) 17 0xdb) m := by
  apply hit.then_segment verifier_image (by decide)
  rw [← Verifier.code, controlCode, show rv.plus (v 5) 0 = v 5 from Nat.mod_eq_of_lt fits]
  refine Link.Reaches.load mapped byte ?_
  dsimp only
  by_cases h : header = 0xdb
  · rw [if_neg (by omega), if_pos h]
    exact Link.Reaches.tail _ _ _ _
  · rw [if_pos h, if_neg h]
    exact Link.Reaches.tail _ _ _ _

theorem control_mismatch {s : Cpu} {domain : Nat → Prop} {v : Registers} {m : RAM} {fuel : Nat}
    (hit : Link.AtPC text domain s fuel 372 v m) :
    Link.AtPC text domain s (fuel+1) 373 (put v 17 0) m := by
  apply hit.then_segment verifier_image (by decide)
  rw [← Verifier.code, show runSegment code rv 1 372 v = .tail (address 373) (put v 17 0) from rfl]
  exact Link.Reaches.tail _ _ _ _

private theorem rejectCode (v : Registers) :
    runSegment code rv 5 373 v =
      .read 8 (rv.plus (v 2) 456) fun ra =>
      .read 8 (rv.plus (v 2) 448) fun saved =>
        let w := put (put (put (put v 1 ra) 8 saved) 2 (rv.plus (v 2) 464)) 10 (rv.plus (v 17) 0)
        dispatch code.length (jalrTarget ra 0) w (runSegment code rv 0) := by
  rfl

/-- Both failing size checks and the header mismatch reach this return. -/
theorem control_reject {s : Cpu} {domain : Nat → Prop} {v : Registers}
    {m : RAM} {fuel pc : Nat} (hit : Link.AtPC text domain s fuel 373 v m)
    (zero : v 17 = 0) (room : v 2+464 < 2^64) (stack : Mapped domain 16 (v 2+448))
    (link : readLE m 8 (v 2+456) = address pc) :
    ∃ u, u 10 = 0 ∧ u 2 = v 2+464 ∧ u 8 = readLE m 8 (v 2+448) ∧
      Link.AtPC text domain s (fuel+5) pc u m := by
  let t := put (put v 1 (address pc)) 8 (readLE m 8 (v 2+448))
  refine ⟨put (put t 2 (v 2+464)) 10 0, rfl, rfl, rfl, ?_⟩
  apply hit.then_segment verifier_image (k := 5) (by decide)
  have size : address pc < 2^64 := link ▸ read_fits _ _ _
  rw [← Verifier.code, rejectCode, zero,
    show rv.plus (v 2) 456 = v 2+456 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2) 448 = v 2+448 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2) 464 = v 2+464 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) link ?_
  refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) rfl ?_
  dsimp only
  rw [target_aligned size (by unfold address origin; omega), dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
