import Zstd.Build.State

/-! The loop pointer addresses the bit count, three bytes into each
    row. The end pointer follows the same convention. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

noncomputable section

structure RowState (w t : Registers) (log i : Nat) : Prop where
  kept : Preserved (put w 2 (sp w)) t
  cursor : t 10 = w 10 + 4 * i + 3
  depth : t 11 = log
  next : t 12 = counters w
  two : t 13 = 2
  size : t 14 = 2^log
  last : t 5 = w 10 + 4 * 2^log + 3
  scale : t 6 = 0x01010101
  pairs : t 15 = 0x55555555
  quads : t 16 = 0x33333333
  bytes : t 17 = 0x0f0f0f0f

def rowMemory (w : Registers) (m : RAM) (log i x state : Nat) :=
  let bits := log - state.log2
  let a := storeLE m 2 (counters w + 2 * x) (state+1)
  let b := storeLE a 2 (w 10 + 4 * i) (state * 2^bits - 2^log)
  storeLE b 1 (w 10 + 4 * i + 3) bits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
