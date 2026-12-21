import RegScript.Nano.Walk.CurveState
import RegScript.Nano.Walk.Transaction

namespace RegScript.NanoBase
namespace WalkTransaction

/-- Write the complete initialized digest state as one contiguous range.
The adjacent SHA workspace and every caller input remain untouched. -/
def cacheState (w : Layout width m) := w.inside (Product.left stateWidth WalkSha.width)

def cacheFrame (w : Layout width m) (f : Frame m) : Frame m :=
  (cacheState w).put f fun i => decide (i.val<32)

theorem cacheFrame_eq (w : Layout width m) (f : Frame m) :
    run (initializeCache w) f=some (cacheFrame w f) := by
  unfold initializeCache
  rw [Layout.link_eq,Product.constant_eq]; rfl

end WalkTransaction
namespace WalkCurve

def initialFrame (w : Layout width m) (f : Frame m) : Frame m :=
  (mode w).put f fun i => (1:Nat).testBit i.val

end WalkCurve

/-- Crypto setup writes the digest-cache state and the named curve mode.
Two range writes implement the scalar initializers on arbitrary frames. -/
def cryptoInit (cache : Layout WalkTransaction.width m) (curve : Layout WalkCurve.width m) (f : Frame m) : Frame m :=
  WalkCurve.initialFrame curve (WalkTransaction.cacheFrame cache f)

theorem cryptoInit_eq (cache : Layout WalkTransaction.width m) (curve : Layout WalkCurve.width m) (f : Frame m) :
    run ((WalkTransaction.initializeCache cache).seq (WalkCurve.init curve)) f=some (cryptoInit cache curve f) := by
  rw [run,WalkTransaction.cacheFrame_eq,Option.bind_some,WalkCurve.init_eq]; rfl

theorem cryptoInit_keep (cache : Layout WalkTransaction.width m) (curve : Layout WalkCurve.width m) (f : Frame m) (j : Fin m)
    (outsideCache : (WalkTransaction.cacheState cache).localPin j=none)
    (outsideMode : (WalkCurve.mode curve).localPin j=none) :
    cryptoInit cache curve f j=f j := by
  simp [cryptoInit,WalkCurve.initialFrame,WalkTransaction.cacheFrame,Layout.put,outsideMode,outsideCache]

end RegScript.NanoBase
