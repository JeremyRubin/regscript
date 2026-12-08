import RegScript.Preflight
import RegScript.WireFuel

namespace RegScript.Wire

/-- Scan a physical interval with exactly the fuel supplied by its bytes. -/
def scanPart (ifs loops : Nat) (bytes : Bytes) : PreflightResult :=
  preflightRange bytes.length ifs loops bytes

private theorem eraseRange (fuel off i d : Nat) (bs : Bytes) (rev : List Instr)
    (enough : bs.length ≤ fuel) :
    PreflightResult.ofScan (scanRange fuel off i d bs rev) = scanPart i d bs := by
  rw [← preflightRange_eq, preflightRange_eq fuel 0 i d bs [], scanPart,
    preflightRange_eq bs.length 0 i d bs [], scanRange_fuel_irrelevant fuel bs.length _ _ _ _ _ enough (Nat.le_refl _)]

theorem scanPart_nil (i d : Nat) : scanPart i d [] = .complete := by
  rw [scanPart, preflightRange_eq [].length 0 i d [] []]; rfl

/-- After one header the physically contiguous child ranges are scanned in
order. A marker or a framing failure stops the remaining traversal. -/
theorem scanPart_cons (i d : Nat) (h : UInt8) (tail : Bytes) :
    scanPart i d (h :: tail) =
      match frame h tail with
      | none => .malformed
      | some .success => .marker
      | some (.op _ rest) => scanPart i d rest
      | some (.loop _ body rest) =>
        if d ≥ 4 then .malformed else
          (scanPart i (d+1) body).continueWith (scanPart i d rest)
      | some (.branch _ _ yes no rest) =>
        if i ≥ 32 then .malformed else
          (scanPart (i+1) d yes).continueWith
            ((scanPart (i+1) d no).continueWith (scanPart i d rest)) := by
  conv => lhs; rw [scanPart, preflightRange_eq (h :: tail).length 0 i d _ []]
  simp only [List.length_cons, scanRange]
  cases fr : frame h tail with
  | none => rfl
  | some f =>
    have bound := frame_pendingBytes_le _ _ _ fr
    cases f with
    | success => rfl
    | op args rest => exact eraseRange _ _ _ _ _ _ bound
    | loop count body rest =>
      simp only [Frame.pendingBytes] at bound
      by_cases limit : d ≥ 4
      · simp [limit, PreflightResult.ofScan]
      simp only [limit, ↓reduceIte]
      rw [← eraseRange tail.length (0+3) i (d+1) body [] (by omega)]
      cases scanRange tail.length (0+3) i (d+1) body [] <;>
        first | rfl | exact eraseRange _ _ _ _ _ _ (by omega)
    | branch cond size yes no rest =>
      simp only [Frame.pendingBytes] at bound
      by_cases limit : i ≥ 32
      · simp [limit, PreflightResult.ofScan]
      simp only [limit, ↓reduceIte]
      rw [← eraseRange tail.length (0 + size) (i+1) d yes [] (by omega),
        ← eraseRange tail.length (0 + size + yes.length) (i+1) d no [] (by omega)]
      cases scanRange tail.length (0 + size) (i+1) d yes [] <;> first | rfl | skip
      cases scanRange tail.length (0 + size + yes.length) (i+1) d no [] <;>
        first | rfl | exact eraseRange _ _ _ _ _ _ (by omega)

end RegScript.Wire
