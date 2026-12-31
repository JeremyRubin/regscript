import ZstdFseHeader
import ZstdFseInitCode
import ZstdFseWidth
import Link.Fill

/-! The remaining input, bit reservoir and width masks at the first
  frequency. The two memory changes are the log output and all 53
  local signed halfwords, in machine order. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def initRAM (w : Registers) (m : RAM) :=
  Link.fillBytes (storeLE (saved w m) 4 (w 12) (log w m)) (sp w+14) 0 106

structure InitReady (w : Registers) (m : RAM) (t : Registers) : Prop where
  masks : WidthMasks t
  fixed : Fixed w t
  srcNext : t 21 = src w m+1
  ptr : t 21 < 2^64
  left : t 9 = size w m-1
  bits : t 18 = byte w m / 16
  cached : t 30 = 4
  remaining : t 19 = 2^log w m
  count : t 13 = 0
  nonzero : t 14 = 0
  alphabet : t 15 = w 14
  depth : t 8 = log w m
  frequencies : t 20 = sp w+14
  cursor : t 12 = w 10
  table : t 10 = w 11
  minusOne : t 17 = 2^64-1
  one : t 5 = 1
  three : t 6 = 3
  small : t 19 ≤ 512

variable {domain : Nat → Prop} {w t : Registers} {m : RAM}

theorem InitReady.live (h : InitReady w m t) : 0 < t 19 := by
  rw [h.remaining]
  exact Nat.pow_pos (by decide)

theorem initRAM.zero (w : Registers) (m : RAM) (k : Nat)
    (lo : sp w+14 ≤ k) (hi : k < sp w+120) : initRAM w m k = 0 := by
  rw [initRAM, Link.fillBytes, if_pos (by omega)]
  rfl

theorem initRAM.keep (w : Registers) (m : RAM) (k : Nat)
    (localOut : k < sp w+14 ∨ sp w+120 ≤ k) (logOut : k < w 12 ∨ w 12+4 ≤ k) :
    initRAM w m k = saved w m k := by
  rw [initRAM, Link.fillBytes, if_neg (by omega), store_outside _ _ _ _ _ logOut]

theorem initRAM.stored (w : Registers) (m : RAM)
    (apart : w 12+4 ≤ sp w+14 ∨ sp w+120 ≤ w 12) :
    readLE (initRAM w m) 4 (w 12) = log w m := by
  refine (read_same (other := storeLE (saved w m) 4 (w 12) (log w m)) 4 (w 12) ?_).trans
    (read_store (saved w m) 4 (w 12) (log w m) (by unfold log; omega))
  intro i lo hi
  rw [initRAM, Link.fillBytes, if_neg (by omega)]

def initCall (w : Registers) (m : RAM) :=
  put (setupRegs rv (logRegs rv (initial w m) (byte w m))) 1 (address (ZstdPC.readFse+50))

theorem initCall.dest (h : Input domain w) : initCall w m 10 = sp w+14 := by
  have := h.top
  have := h.fits 2
  exact Nat.mod_eq_of_lt (show sp w+14 < 2^64 by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
