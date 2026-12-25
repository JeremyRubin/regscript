import ExecHashFrame
import SourceBorrow
import RegScript.Common

/-! PATH serializes the index from right to left. The leaf and
  parent loops use different registers for the same four operations.
  The stop pointer is one byte before the destination. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def addressNext (op : Alu) (w : Registers) (dst src : Nat) :=
  put (put w dst (op.plus (w dst) (2^64-1))) src (op.right (w src) 8)

def AddressLoop (code : List Insn) (site dst src stop : Nat) : Prop :=
  ∀ op w, runSegment code op 4 site w =
    let t := addressNext op w dst src
    .write 1 (op.plus (w dst) 0) (op.byte (w src))
      (if t dst ≠ w stop then .tail (address site) t else .tail (address (site+4)) t)

def addressLeaf (op : Alu) (w : Registers) :=
  let t := put (put w 11 (op.plus (w 11) (w 21))) 10 (op.plus (w 2) 63)
  put t 12 (op.plus (w 19) 0)

structure PathAddressCode (code : List Insn) (start : Nat) : Prop where
  parentLoop : AddressLoop code (start+450) 10 11 24
  setup : ∀ op w, runSegment code op 3 (start+475) w =
    .tail (address (start+478)) (addressLeaf op w)
  leafLoop : AddressLoop code (start+478) 11 12 10

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start site fuel index width k dst src stop : Nat}

private theorem AddressLoop.step (code : AddressLoop (loadLinked text 0) site dst src stop)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m)
    (stack : Stack domain v pc) (separate : dst ≠ src)
    (ptr : w dst = base v+64+k) (limit : w stop = base v+63) (small : k < 8) :
    let a := storeLE m 1 (base v+64+k) (w src%256)
    ∃ u, (∀ j, j ≠ dst → j ≠ src → u j = w j) ∧ u src = w src >>> 8 ∧
      (k ≠ 0 → u dst = base v+64+(k-1)) ∧
      Link.AtPC text domain s (fuel+4) (if k = 0 then site+4 else site) u a := by
  have := stack.top
  have := stack.fits 2
  have addr : addressNext rv w dst src dst = base v+63+k := by
    simp only [addressNext, put, if_neg separate, ↓reduceIte, ptr, rv, add]
    omega
  refine ⟨addressNext rv w dst src, fun j p q => (if_neg q).trans (if_neg p),
    if_pos rfl, fun nz => addr.trans (by omega), ?_⟩
  apply hit.then_segment image (by decide)
  rw [code rv w, ptr, show rv.plus (base v+64+k) 0 = base v+64+k from
    Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  rw [addr, limit]
  by_cases last : k = 0
  · rw [if_neg (by omega), if_pos last]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (by omega : base v+63+k ≠ base v+63), if_neg last]
  exact Link.Reaches.tail _ _ _ _

private theorem AddressLoop.bytes (code : AddressLoop (loadLinked text 0) site dst src stop)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m)
    (stack : Stack domain v pc) (regs : dst ≠ src ∧ stop ≠ dst ∧ stop ≠ src)
    (ptr : w dst = base v+64+k) (limit : w stop = base v+63)
    (value : w src = index >>> (8*(width-1-k))) (small : k < width) (bound : width ≤ 8) :
    ∃ f u a, (∀ j, j ≠ dst → j ≠ src → u j = w j) ∧
      (∀ j, j < base v+64 ∨ base v+64+k < j → a j = m j) ∧
      (∀ j, j ≤ k → readLE a 1 (base v+64+j) = (index >>> (8*(width-1-j)))%256) ∧
      Link.AtPC text domain s f (site+4) u a := by
  induction k generalizing fuel w m with
  | zero =>
    obtain ⟨u, keep, _, _, done⟩ := code.step image hit stack regs.1 ptr limit (by omega)
    refine ⟨_, u, _, keep, fun j away => store_outside _ _ _ _ _ (by omega), ?_, done⟩
    intro j le
    have : j = 0 := by omega
    subst j
    rw [← value]
    exact read_store _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 256))
  | succ k ih =>
    obtain ⟨u, keep, rest, advance, step⟩ := code.step image hit stack regs.1 ptr limit (by omega)
    rw [if_neg (by omega)] at step
    have shifted : u src = index >>> (8*(width-1-k)) := by
      rw [rest, value, ← Nat.shiftRight_add, show 8*(width-1-(k+1))+8 = 8*(width-1-k) by omega]
    obtain ⟨_, t, a, stable, same, bytes, done⟩ := ih step (advance (by omega))
      ((keep stop regs.2.1 regs.2.2).trans limit) shifted (by omega)
    refine ⟨_, t, a, fun j p q => (stable j p q).trans (keep j p q), fun j away =>
      (same j (by omega)).trans (store_outside _ _ _ _ _ (by omega)), ?_, done⟩
    intro j le
    by_cases last : j = k+1
    · subst j
      rw [← value]
      exact (read_same _ _ (fun r lo hi => same r (by omega))).trans
        (read_store _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 256)))
    exact bytes j (by omega)

private theorem AddressLoop.run (code : AddressLoop (loadLinked text 0) site dst src stop)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m)
    (frame : Frame domain v w pc m) (regs : dst ≠ src ∧ stop ≠ dst ∧ stop ≠ src)
    (temps : volatile dst = true ∧ volatile src = true)
    (ptr : w dst = base v+64+(width-1)) (value : w src = index) (limit : w stop = base v+63)
    (positive : 1 ≤ width) (bound : width ≤ 8) :
    ∃ f u a, Frame domain v u pc a ∧ (∀ j, j ≠ dst → j ≠ src → u j = w j) ∧
      (∀ j, j < base v+64 ∨ base v+64+width ≤ j → a j = m j) ∧
      SourceOp.Borrow domain a (base v+64) (VM.bigEndian index width) ∧
      Link.AtPC text domain s f (site+4) u a := by
  obtain ⟨_, u, a, kept, same, bytes, done⟩ := code.bytes (index := index) (width := width)
    image hit frame.stack regs ptr limit (by simpa using value) (by omega) bound
  have stable : Preserved w u := fun j quiet =>
    kept j (by rintro rfl; rw [temps.1] at quiet; contradiction)
      (by rintro rfl; rw [temps.2] at quiet; contradiction)
  have := frame.stack.top
  have := frame.stack.fits 2
  have len : (VM.bigEndian index width).length = width := by simp [VM.bigEndian]
  refine ⟨_, u, a, frame.keep stable (fun j lo hi => same j (by omega)), kept,
    fun j away => same j (by omega), ⟨by omega, fun j lo hi => frame.stack.mapped j
      (by omega) (by omega), ?_⟩, done⟩
  intro j b found
  obtain ⟨hj, eq⟩ := List.getElem?_eq_some_iff.mp found
  have byte : b = UInt8.ofNat (index >>> (8*(width-1-j))) := by
    rw [← eq]
    simp [VM.bigEndian, List.getElem_reverse, Nat.sub_sub]
  rw [byte]
  exact bytes j (by omega)

theorem PathAddressCode.level (code : PathAddressCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+450) w m)
    (frame : Frame domain v w pc m)
    (dst : w 10 = base v+64+(width-1)) (value : w 11 = index) (stop : w 24 = base v+63)
    (positive : 1 ≤ width) (bound : width ≤ 8) :
    ∃ f u a, Frame domain v u pc a ∧ (∀ j, j ≠ 10 → j ≠ 11 → u j = w j) ∧
      (∀ j, j < base v+64 ∨ base v+64+width ≤ j → a j = m j) ∧
      SourceOp.Borrow domain a (base v+64) (VM.bigEndian index width) ∧
      Link.AtPC text domain s f (start+454) u a :=
  code.parentLoop.run image hit frame (by decide) (by decide) dst value stop positive bound

theorem PathAddressCode.leaf (code : PathAddressCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+475) w m)
    (frame : Frame domain v w pc m) (dst : w 11 = base v+64)
    (high : w 21 = width-1) (value : w 19 = index)
    (positive : 1 ≤ width) (bound : width ≤ 8) (fits : index < 2^64) :
    ∃ f u a, Frame domain v u pc a ∧ (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → u j = w j) ∧
      (∀ j, j < base v+64 ∨ base v+64+width ≤ j → a j = m j) ∧
      SourceOp.Borrow domain a (base v+64) (VM.bigEndian index width) ∧
      Link.AtPC text domain s f (start+482) u a := by
  let t := addressLeaf rv w
  have := frame.stack.top
  have := frame.stack.fits 2
  have ptr : t 11 = base v+64+(width-1) := by
    change rv.plus (w 11) (w 21) = _
    rw [dst, high]
    exact Nat.mod_eq_of_lt (by omega)
  have indexVal : t 12 = index :=
    (congrArg (rv.plus · 0) value).trans (Nat.mod_eq_of_lt fits)
  have stop : t 10 = base v+63 :=
    (congrArg (rv.plus · 63) frame.sp).trans (Nat.mod_eq_of_lt (by omega))
  have live : Frame domain v t pc m := by
    unfold t addressLeaf
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have step := hit.then_tail image (by decide) (code.setup rv w)
  obtain ⟨f, u, a, held, keep, result⟩ := code.leafLoop.run image step live (by decide)
    (by decide) ptr indexVal stop positive bound
  exact ⟨f, u, a, held, fun j x y z =>
    (keep j y z).trans ((if_neg z).trans ((if_neg x).trans (if_neg y))), result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
