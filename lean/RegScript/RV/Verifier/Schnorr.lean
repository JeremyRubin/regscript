import RegScript.RV.Segment
import RegScript.RV.Verifier.Code

/-! The linked CPU's decision after the host returns from Schnorr.
The service status in a0 and its result byte have separate meanings.
Only a completed service can reach the byte load. -/
namespace RegScript.RV64.Verifier.Schnorr

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def policy := 5333

private theorem overwrite (w : Registers) (x y : Nat) :
    put (put w 10 x) 10 y = put w 10 y := by
  funext i
  by_cases h : i = 10 <;> simp [put,h]

/-- With no result the machine goes straight to the false epilogue.
The trace contains no read, even if an older result is still on the stack. -/
theorem unavailable (w : Registers) (failed : w 10 = 0) :
    runSegment code rv 1 (policy+1004) w = .tail (address (policy+897)) w := by
  have branch : runSegment code rv 1 (policy+1004) w =
      if w 10 = 0 then .tail (address (policy+897)) w else .tail (address (policy+1005)) w := rfl
  rw [branch, if_pos failed]

theorem select (w : Registers) (done : w 10 = 1) :
    runSegment code rv 3 (policy+1004) w =
      let t := put w 10 13
      if 13 < w 9 then .tail (address (policy+1115)) t else .tail (address (policy+1007)) t := by
  have branch : runSegment code rv 3 (policy+1004) w =
      if w 10 = 0 then runSegment code rv 2 (policy+897) w else
      let t := put w 10 13
      if 13 < w 9 then .tail (address (policy+1115)) t else .tail (address (policy+1007)) t := rfl
  rw [branch, if_neg (by omega)]

/-- Literal expectations e and f compare against the completed verdict.
No register-write service or Boolean destination participates. -/
theorem literal (w : Registers) (expected valid : Bool)
    (selector : w 9 = 14 + expected.toNat) :
    (runSegment code rv 5 (policy+1115) w).reaches
      [.read 1 (rv.plus (w 2) 543) valid.toNat]
      (fun t => t = .tail (address (policy+897)) (put w 10 (expected == valid).toNat)) := by
  have body : runSegment code rv 5 (policy+1115) w =
      .read 1 (rv.plus (w 2) 543) fun bit =>
        let t := put w 10 bit
        let t := put t 10 (rv.join bit 14)
        let t := put t 10 (rv.xor (w 9) (rv.join bit 14))
        .tail (address (policy+897)) (put t 10 (rv.ltU (t 10) 1)) := rfl
  rw [body]
  cases valid <;> cases expected <;>
    simp [Trace.reaches, selector, overwrite, rv, sltu, show ∀ w x, put w 10 x 10 = x from fun _ _ => rfl]

/-- On the register path, even a successful source lookup must have
returned a full eight-byte word before any byte of the claim is read. -/
theorem register_width (w : Registers) :
    runSegment code rv 3 (policy+1015) w =
      .read 8 (rv.plus (w 2) 552) fun n =>
        let t := put (put w 11 n) 12 8
        if n ≠ 8 then .tail (address (policy+897)) t else .tail (address (policy+1018)) t := rfl

/-- Both register and literal checks reach the same equality test.
The register path has assembled the little-endian word into a0, with
the callback result in a2. -/
theorem register_compare (w : Registers) :
    runSegment code rv 4 (policy+1042) w =
      .tail (address (policy+897)) (put w 10 (if w 10 = w 12 then 1 else 0)) := by
  have body : runSegment code rv 4 (policy+1042) w =
      let diff := rv.xor (w 10) (w 12)
      .tail (address (policy+897)) (put (put w 10 diff) 10 (rv.ltU diff 1)) := rfl
  have eq : (w 10 ^^^ w 12) < 1 ↔ w 10 = w 12 := by
    constructor
    · intro h
      have zero : w 10 ^^^ w 12 = 0 := by omega
      have same := congrArg (· ^^^ w 12) zero
      simpa [Nat.xor_assoc] using same
    · intro h
      simp [h]
  rw [body]
  simp [overwrite, rv, sltu, eq]

end RegScript.RV64.Verifier.Schnorr
