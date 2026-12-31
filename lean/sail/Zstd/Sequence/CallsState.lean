import ZstdPC
import Zstd.Sequence.CallsCode
import ZstdSequenceModes
import Zstd.Huffman.SequenceState

/-! After LL, x19 and x21 become the two table pointers. The first
    add uses 2047, the largest signed positive immediate, and the
    second table uses that saved intermediate plus 1025. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

structure NextCall (u t : Registers) (workspace mp count room index mode ret : Nat) : Prop
    extends Fixed u t where
  state : t 10 = u 10
  data : t 11 = sp u+192
  table : t 12 = workspace + (if index = 1 then 2048 else 3072)
  kind : t 13 = index
  mode : t 14 = mode
  link : t 1 = address ret
  out : t 8 = u 13
  work : t 9 = workspace
  frame : t 18 = u 10
  base : t 19 = workspace + (if index = 1 then 2047 else 3072)
  modes : t 20 = mp
  offsets : t 21 = workspace+2048
  count : t 26 = count
  room : t 27 = room

variable {domain : Nat → Prop} {u t v : Registers} {m : RAM}
  {work mp count room mode b ret : Nat}

private theorem offsetMode (b : Nat) : rv.right (rv.left b 58) 62 = b/16%4 := by
  change slli b 58 >>> 62 = _
  rw [slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

private theorem matchMode (b : Nat) : rv.right (rv.left b 60) 62 = b/4%4 := by
  change slli b 60 >>> 62 = _
  rw [slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

private theorem shared (h : Input domain u) (fixed : Fixed u v) (frame : v 18 = u 10) :
    rv.plus (v 18) 0 = u 10 ∧ rv.plus (v 2) 192 = sp u+192 := by
  have := h.top
  have := h.fits 2
  rw [frame,fixed.stack]
  exact ⟨Nat.mod_eq_of_lt (h.fits 10),Nat.mod_eq_of_lt (by omega)⟩

theorem NextCall.offset {n : Nat} (h : Input domain u)
    (first : Sequences.TableCall u t m mp n count mode ZstdPC.block)
    (same : Preserved t v) (bound : readLE m 8 (u 10)+2048 < 2^64) :
    NextCall u (put (offsetArgs rv v b) 1 (address ret)) (readLE m 8 (u 10))
      mp count (u 14-n) 1 (b/16%4) ret := by
  have fixed := first.toFixed.keep same
  have frame := (same 18 rfl).trans first.frame
  have ptr := (same 9 rfl).trans first.work
  have regs : Fixed u (offsetArgs rv v b) := by
    refine ⟨fixed.stack,?_⟩
    intro i q ne free
    have other : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 19 ∧ i ≠ 21 := by
      simp [volatile] at q
      simp [slots] at free
      omega
    simp only [offsetArgs,put,other,↓reduceIte]
    exact fixed.kept i q ne free
  have base : rv.plus (v 9) 2047 = readLE m 8 (u 10)+2047 := by
    rw [ptr]
    exact Nat.mod_eq_of_lt (by omega)
  have offsets : rv.plus (rv.plus (v 9) 2047) 1 = readLE m 8 (u 10)+2048 := by
    rw [base]
    exact Nat.mod_eq_of_lt bound
  have table : rv.plus (rv.plus (rv.plus (v 9) 2047) 1) 0 = readLE m 8 (u 10)+2048 := by
    rw [offsets]
    exact Nat.mod_eq_of_lt bound
  obtain ⟨state,data⟩ := shared h fixed frame
  exact ⟨regs.put (by decide) (by decide) _,state,data,table,rfl,offsetMode b,rfl,
    (same 8 rfl).trans first.out,ptr,frame,base,(same 20 rfl).trans first.modes,
    offsets,(same 26 rfl).trans first.count,(same 27 rfl).trans first.room⟩

theorem NextCall.matchLength (h : Input domain u)
    (prev : NextCall u t work mp count room 1 mode (ZstdPC.block+177))
    (same : Preserved t v) (bound : work+3072 < 2^64) :
    NextCall u (put (matchArgs rv v b) 1 (address ret)) work mp count room 2 (b/4%4) ret := by
  have fixed := prev.toFixed.keep same
  have frame := (same 18 rfl).trans prev.frame
  have regs : Fixed u (matchArgs rv v b) := by
    refine ⟨fixed.stack,?_⟩
    intro i q ne free
    have other : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 19 := by
      simp [volatile] at q
      simp [slots] at free
      omega
    simp only [matchArgs,put,other,↓reduceIte]
    exact fixed.kept i q ne free
  have ptr : v 19 = work+2047 := (same 19 rfl).trans prev.base
  have base : rv.plus (v 19) 1025 = work+3072 := by
    rw [ptr]
    exact Nat.mod_eq_of_lt bound
  have table : rv.plus (rv.plus (v 19) 1025) 0 = work+3072 := by
    rw [base]
    exact Nat.mod_eq_of_lt bound
  obtain ⟨state,data⟩ := shared h fixed frame
  exact ⟨regs.put (by decide) (by decide) _,state,data,table,rfl,matchMode b,rfl,
    (same 8 rfl).trans prev.out,(same 9 rfl).trans prev.work,frame,base,
    (same 20 rfl).trans prev.modes,(same 21 rfl).trans prev.offsets,
    (same 26 rfl).trans prev.count,(same 27 rfl).trans prev.room⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
