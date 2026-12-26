import Zstd.Build.InitCode
import Zstd.Build.InitMemory

namespace RegScript.RV64.SailProof.ZstdOp.Build

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

structure InitRegs (w t : Registers) (log hi i : Nat) : Prop extends Fixed w t log where
  sentinel : t 5 = 65535
  src : t 6 = w 12 + 2 * i
  high : t 15 = hi
  index : t 16 = i
  dst : t 17 = counters w + 2 * i

variable {domain : Nat → Prop} {w t : Registers} {m : RAM}
  {log hi i : Nat} {freq : List Int} {f : Int}

private theorem width (h : Frame domain w log freq) :
    rv.leftWord (rv.plus 0 1) (w 11) = 2^log := by
  have := h.limit
  have := h.valid.hi
  change sllw 1 (w 11) = _
  rw [h.depth,sllw,slli,Nat.mod_eq_of_lt (show log < 32 by omega),
    Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt (show 2^log < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega)]

private theorem nextBase (op : Alu) (w : Registers) :
    startInit op (enter op w) 17 = op.plus (op.plus (w 2) (2^64-112)) 6 := rfl

theorem InitRegs.initial (h : Frame domain w log freq) :
    InitRegs w (startInit rv (enter rv w)) log (2^log) 0 := by
  have := h.stackTop
  have := h.top
  have := h.src
  have := h.limit
  have := h.valid.cap
  have count := h.count
  have stack : rv.plus (w 2) (2^64-112) = sp w := by change (w 2 + (2^64-112)) % 2^64 = _; omega
  have extend : rv.right (rv.left (w 13) 32) 32 = w 13 := by
    change slli (w 13) 32 >>> 32 = _
    rw [slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨⟨?_,rfl,h.depth,rfl,extend,width h⟩,rfl,?_,?_,rfl,?_⟩
  · intro j hj
    have ne : j ≠ 5 ∧ j ≠ 6 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 ∧ j ≠ 16 ∧ j ≠ 17 := by
      simp [volatile] at hj; omega
    simp only [enter,startInit,put,ne,stack,↓reduceIte]
  · change rv.plus (w 12) 0 = _
    change w 12 % 2^64 = w 12
    omega
  · change rv.plus (rv.leftWord (rv.plus 0 1) (w 11)) 0 = _
    rw [width h]
    exact Nat.mod_eq_of_lt (show 2^log < 2^64 by omega)
  rw [nextBase,stack]
  exact Nat.mod_eq_of_lt (show sp w+6 < 2^64 by omega)

theorem InitRegs.temp (p : InitRegs w t log hi i) (j x : Nat) (ok : j = 7 ∨ j = 28) :
    InitRegs w (put t j x) log hi i := by
  rcases ok with rfl | rfl
  all_goals exact ⟨⟨p.kept.trans (Preserved.put_reg _ _ _ rfl),p.table,p.depth,p.input,
    p.count,p.size⟩,p.sentinel,p.src,p.high,p.index,p.dst⟩

private theorem rareIndex (op : Alu) (t : Registers) :
    rareInit op t 15 = op.addWord (t 15) (2^64-1) := rfl

private theorem rareAddr (op : Alu) (t : Registers) :
    rareInit op t 28 =
      op.plus (t 10) (op.right (op.left (op.addWord (t 15) (2^64-1)) 32) 30) := rfl

theorem InitRegs.dec (p : InitRegs w t log hi i) (h : Frame domain w log freq)
    (pos : 0 < hi) (bound : hi ≤ 2^log) :
    InitRegs w (rareInit rv t) log (hi-1) i ∧
    rv.plus (rareInit rv t 28) 2 = sym w (hi-1) := by
  have := h.dest
  have := h.limit
  have sub : rv.addWord (t 15) (2^64-1) = hi-1 := by
    have clamp : (hi + (2^64-1)) % 2^32 = hi-1 := by omega
    simp only [p.high,rv,addw,clamp]
    rw [sx,if_pos (by omega)]
  refine ⟨⟨⟨?_,p.table,p.depth,p.input,p.count,p.size⟩,p.sentinel,p.src,
    (rareIndex rv t).trans sub,p.index,p.dst⟩,?_⟩
  · intro j hj
    have ne : j ≠ 15 ∧ j ≠ 28 := by simp [volatile] at hj; omega
    simp only [rareInit,put,ne,↓reduceIte]
    exact p.kept j hj
  rw [rareAddr,sub,p.table]
  change ((w 10 + (slli (hi-1) 32 >>> 30)) % 2^64 + 2) % 2^64 = _
  rw [slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (show (hi-1) * 2^32 < 2^64 by omega),
    Nat.shiftRight_eq_div_pow,sym]
  omega

theorem InitRegs.inc (p : InitRegs w t log hi i) (h : Frame domain w log freq)
    (slot : i < freq.length) : InitRegs w (nextInit rv t) log hi (i+1) := by
  have := h.top
  have := h.stackTop
  have := h.src
  have := h.valid.cap
  refine ⟨⟨?_,p.table,p.depth,p.input,p.count,p.size⟩,p.sentinel,?_,p.high,?_,?_⟩
  · intro j hj
    have ne : j ≠ 6 ∧ j ≠ 16 ∧ j ≠ 17 := by simp [volatile] at hj; omega
    simp only [nextInit,put,ne,↓reduceIte]
    exact p.kept j hj
  · change (t 6 + 2) % 2^64 = _
    rw [p.src]; omega
  · change (t 16 + 1) % 2^64 = _
    rw [p.index]; omega
  change (t 17 + 2) % 2^64 = _
  rw [p.dst,counters]
  omega

theorem nonnegative {x : Nat} (hx : x ≤ 512) :
    rv.signedKey (rv.left x 48) ≥ rv.signedKey 0 := by
  change (slli x 48 ^^^ 2^63) ≥ (0 ^^^ 2^63)
  have small : slli x 48 < 2^63 := by rw [slli,Nat.shiftLeft_eq]; omega
  apply Nat.le_of_not_gt
  change ¬(slli x 48 ^^^ 2^63) < (0 ^^^ 2^63)
  rw [Nat.zero_xor,← Nat.div_eq_zero_iff_lt (by decide : 0 < 2^63),
    Nat.xor_div_two_pow,Nat.div_self (by decide),Nat.div_eq_of_lt small,Nat.zero_xor]
  decide

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
