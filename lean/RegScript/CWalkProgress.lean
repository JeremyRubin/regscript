namespace RegScript.Native

/-- A continuing preflight advances its physical cursor, pops a frame, or
opens the false IF range at the same cursor and depth. -/
@[export regscript_scan_advanced]
def scanAdvanced (oldPC pc : UInt64) (oldDepth depth : UInt32) (wasEnd isEnd : Bool) : Bool :=
  oldPC < pc || (oldPC == pc && (depth < oldDepth ||
    (depth == oldDepth && wasEnd && !isEnd)))

def scanRank (size pc depth : Nat) (atEnd : Bool) :=
  (size - pc) * 74 + 2 * depth + atEnd.toNat

theorem scanRank_decreases (size : Nat) (oldPC pc : UInt64) (oldDepth depth : UInt32)
    (wasEnd isEnd : Bool) (within : pc.toNat ≤ size) (depthLimit : depth.toNat ≤ 36)
    (progress : scanAdvanced oldPC pc oldDepth depth wasEnd isEnd) :
    scanRank size pc.toNat depth.toNat isEnd < scanRank size oldPC.toNat oldDepth.toNat wasEnd := by
  cases wasEnd <;> cases isEnd <;>
    simp [scanAdvanced, scanRank, UInt64.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt,
      ← UInt64.toNat_inj, ← UInt32.toNat_inj] at * <;> omega

end RegScript.Native
