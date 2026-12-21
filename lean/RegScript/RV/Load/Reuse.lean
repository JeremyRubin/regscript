import RegScript.RV.Load.Single

namespace RegScript.RVReadLiterals
open RV64 Zstd

set_option maxRecDepth 16384
set_option maxHeartbeats 1100000

/-- Stream setup uses the full 92-byte literal record. The initial
header checks only need its first 16 bytes. -/
structure StreamRoom (r : Registers) (f src n : Nat) : Prop where
  room : r 13+92 ≤ 2^64
  stack : r 13+92 ≤ f ∨ f+640 ≤ r 13
  source : src+n ≤ r 13 ∨ r 13+92 ≤ src
  reader : r 11+16 ≤ r 13 ∨ r 13+92 ≤ r 11

/-- The reused table path keeps the existing tree. Only the payload's
reverse marker still determines success after the header checks. -/
theorem drive_reuse_return {r s : Registers} {m : RAM} {f src n bytes count size log : Nat}
    {payload tail : ByteArray} (k : Nat) (layout : Layout r f src n)
    (room : StreamRoom r f src n) (prior : FrameLog r m f log)
    (live : 0 < log) (small : log < 2^31) (short : count < 2^31)
    (fits : bytes+size ≤ n) (limit : size ≤ 4000000) (len : payload.size = size)
    (sp : s 2 = f) (fmt : s 8 = 0) (frame : s 10 = r 10) (record : s 13 = r 13)
    (base : s 14 = src+bytes) (extent : s 20 = size) (fixedRegs : ∀ i, fixed i → s i = r i)
    (data : CodedInput (payloadMemory r m f src n 3 bytes count size)
      (r 11) (r 13) (src+bytes) 3 count payload tail) :
    let after := payloadMemory r m f src n 3 bytes count size
    let run := (execute rv code (k+63) 154 s).drive after
    Returned r (if (startBits payload).isSome then 1 else 0) run.1 ∧
      run.2 = singleMemory after (r 13) (src+bytes) count payload := by
  intro after run
  have endPtr := layout.endPtr
  have separate := room.source
  have first := drive_prior (k+61) frame prior.room (prior.preserved src n 3 bytes count size)
    live small
  obtain ⟨j, t, time, step, value, stack, same⟩ :=
    drive_single (s := put s 10 log) (k+14) payload fmt record base (extent.trans len.symm)
      data.length short room.room (by omega) (by omega) (by omega) data.compressed
  have saved (p : Nat) (lo : f ≤ p) (hi : p < f+640) :
      singleMemory after (r 13) (src+bytes) count payload p =
        applyStores (Spill.saves r f spills) m p := by
    have := room.stack
    rw [single_outside (by omega)]
    exact layout.saved _ _ _ _ _ p lo hi
  have stable (i : Nat) (hi : fixed i) : t i = r i :=
    (same i hi).trans ((if_neg (by unfold fixed at hi; omega : i ≠ 10)).trans (fixedRegs i hi))
  have exit := drive_return (s := t) (j-14) layout.room layout.stack (stack.trans sp)
    layout.ret layout.fits stable saved
  rw [show j-14+14 = j by omega, value] at exit
  unfold run after
  rw [first, step]
  exact exit

end RegScript.RVReadLiterals
