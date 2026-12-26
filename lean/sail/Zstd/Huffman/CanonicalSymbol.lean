import Zstd.Huffman.CanonicalProgress

/-! A zero weight has no code. A positive weight w selects a span
    of 2^(w-1) cells, each with a code length of log+1-w bits. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Canonical

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure Emitter (v r : Registers) (ws done : List Nat) (log w j : Nat) : Prop
    extends Symbol v r ws log done.length where
  slot : r 7 = Histogram.slot v w
  word : r 28 = packed log done.length w
  current : r 29 = cursor ws done w+j
  left : r 30 = 2^(w-1)-j

variable {domain : Nat → Prop} {v r : Registers} {m a : RAM}
  {ws done rest : List Nat} {log w fuel start : Nat} {text : List Nat} {s : Cpu}

theorem SymbolCode.fetch (code : SymbolCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+621) r a)
    (h : Input domain v m ws log) (part : ws = done ++ w::rest)
    (reg : Symbol v r ws log done.length) (mem : Progress v m a ws done log) :
    ∃ u, Symbol v u ws log done.length ∧ u 30 = w ∧
      Link.AtPC text domain s (fuel+3) (if w = 0 then start+619 else start+624) u a := by
  have := h.top
  have := h.symbolBound part
  have len : ws.length = done.length+1+rest.length := by simp [part]; omega
  let p := v 2+212+done.length
  have addr : rv.plus (r 16) (r 15) = p := by
    rw [reg.index,reg.weights]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨put (put r 7 p) 30 w,⟨?_,reg.count,reg.table,reg.depth,reg.index,reg.weights,
    reg.one⟩,rfl,?_⟩
  · intro j free
    have same := reg.keep j free
    simp at free
    simp only [put,free,↓reduceIte,same]
  apply hit.then_segment image (by decide)
  rw [code.load,addr]
  dsimp only
  rw [show rv.plus p 0 = p from Nat.mod_eq_of_lt (by unfold p; omega)]
  refine Link.Reaches.load (fun i lo hi => h.weights i (by unfold p at lo; omega)
    (by unfold p at hi; omega)) (mem.weight h part) ?_
  by_cases zero : w = 0
  · rw [if_pos zero,if_pos zero]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg zero,if_neg zero]
  exact Link.Reaches.tail _ _ _ _

private theorem entryFields (op : Alu) (r : Registers) (idx : Nat) :
    let t := entry op r idx
    t 7 = lookup op r ∧ t 28 = op.join (op.subWord (r 11) (r 30)) (op.left (r 15) 8) ∧
    t 29 = op.signed 32 idx ∧ t 30 = op.leftWord (r 17) (op.plus (r 30) (2^64-1)) ∧
    (∀ i, i ∉ [7,28,29,30,31] → t i = r i) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [entry,put,free,↓reduceIte]

private theorem amount (x delta : Nat) (pos : 0 < x) (hi : x ≤ 11)
    (neg : delta = 2^64-1) : rv.leftWord 1 (rv.plus x delta) = 2^(x-1) := by
  have lower : rv.plus x delta = x-1 := by change add x delta = _; unfold add; omega
  rw [lower]
  have size : 2^(x-1) ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : x-1 ≤ 10)
  change sllw _ _ = _
  rw [sllw,slli,Nat.mod_eq_of_lt (by omega : x-1 < 32),Nat.shiftLeft_eq,Nat.one_mul,
    Nat.mod_eq_of_lt (by omega : 2^(x-1) < 2^64),Nat.mod_eq_of_lt (by omega : 2^(x-1) < 2^32),
    sx,if_pos (by omega)]

private theorem pack (log i w : Nat) (small : log ≤ 11) (fits : i < 256)
    (used : w ≤ log) :
    rv.join (rv.subWord (log+1) w) (rv.left i 8) = packed log i w := by
  have bits : rv.subWord (log+1) w = log+1-w := by
    change subw _ _ = _
    unfold subw sx
    split <;> omega
  rw [bits]
  change (log+1-w) ||| slli i 8 = _
  rw [slli,Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : log+1-w < 2^8),Nat.shiftLeft_eq]
  rfl

theorem SymbolCode.beginWrite (code : SymbolCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+624) r a)
    (h : Input domain v m ws log) (part : ws = done ++ w::rest) (pos : 0 < w)
    (reg : Symbol v r ws log done.length) (mem : Progress v m a ws done log)
    (value : r 30 = w) :
    ∃ t, Emitter v t ws done log w 0 ∧ Link.AtPC text domain s (fuel+8) (start+632) t a := by
  have hi := h.present part
  have := h.hi
  have := h.cap
  have size : cursor ws done w ≤ 2^log := Nat.le_trans (Nat.le_add_right ..) (h.room part pos)
  obtain ⟨bound,mapped⟩ := h.address hi
  have addr : lookup rv r = Histogram.slot v w := by
    rw [lookup,reg.table,value,Histogram.slot]
    change add _ (slli w 2) = _
    rw [add,slli,Nat.shiftLeft_eq]
    unfold Histogram.slot at bound
    omega
  obtain ⟨ptr,word,idx,count,keep⟩ := entryFields rv r (cursor ws done w)
  refine ⟨entry rv r (cursor ws done w),⟨⟨?_,reg.count,reg.table,reg.depth,reg.index,reg.weights,reg.one⟩,ptr.trans addr,?_,
    idx.trans (if_pos (by omega)),?_⟩,?_⟩
  · intro i free
    exact (keep i (by simp at free; simp; omega)).trans (reg.keep i free)
  · rw [word,reg.depth,value,reg.index,pack _ _ _ h.hi (h.symbolBound part) hi]
  · rw [count,reg.one,value,amount w _ pos (by omega) rfl,Nat.sub_zero]
  apply hit.then_segment image (by decide)
  rw [code.prepare,addr,show rv.plus (Histogram.slot v w) 0 = Histogram.slot v w from
    Nat.mod_eq_of_lt bound]
  exact Link.Reaches.load mapped (mem.ranks w pos hi) (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Canonical
