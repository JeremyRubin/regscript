import WalkExecConstantID
import WalkExecInitialRom
import WalkHelper

/-! Assigned SPECSTR IDs 16 through 22 use a separate table of
  forty-byte streaming states. The writer receives an address in
  the linked image and there is no second debit after dispatch. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace InitialState

def layout : Helper :=
  ⟨16, 8, [(1,8)], by decide, by decide, by decide, by decide, by decide, by decide⟩

def args (op : Alu) (t : Registers) :=
  let t := put (put t 13 (op.left (t 12) 3)) 12 (op.left (t 12) 5)
  let t := put (put t 12 (op.plus (t 12) (t 13))) 13 0x1d000
  let t := put t 13 (op.plus (t 13) (2^64-1726))
  let t := put t 12 (op.plus (t 12) (t 13))
  put (put t 12 (op.plus (t 12) (2^64-640))) 13 (op.plus 0 40)

structure Code (code : List Insn) (start writer : Nat) : Prop where
  push : layout.prologue code (start+6489)
  setup : ∀ op w, runSegment code op 8 (start+6491) w =
    .tail (address (start+6499)) (args op w)
  call : Replay.callTarget code (start+6499) = some (address writer)
  pop : Link.Epilogue code (start+6501) 16 layout.regs

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc p len start policy fuel writer : Nat}
  {b id tag : UInt8} {rest : List UInt8}

private theorem pointer_eq (index : t 12 = id.toNat) (low : 16 ≤ id.toNat) :
    args rv t 12 = pointer id := by
  have raw (op : Alu) : args op t 12 =
      op.plus (op.plus (op.plus (op.left (t 12) 5) (op.left (t 12) 3))
        (op.plus 0x1d000 (2^64-1726))) (2^64-640) := rfl
  rw [raw, index]
  exact (show ∀ i : Fin 256, 16 ≤ i.val →
    rv.plus (rv.plus (rv.plus (rv.left i.val 5) (rv.left i.val 3))
      (rv.plus 0x1d000 (2^64-1726))) (2^64-640) = pointer (UInt8.ofFin i) by
    decide +kernel) id.toFin low

/-- Preserve the outer walk spills and the nested return address
  across the writer, which can itself invoke a register or bank copy. -/
structure Writer (domain : Nat → Prop) (v u t : Registers) (pc start : Nat)
    (b id : UInt8) (m a : RAM) : Prop extends Nested layout domain v pc u m t a where
  resume : u 1 = address (start+375)
  link : t 1 = address (start+6501)
  machine : t 10 = v 10
  dst : t 11 = b.toNat % 16
  ptr : t 12 = pointer id
  size : t 13 = 40

theorem Code.enter (code : Code (loadLinked text 0) start writer)
    (constant : ConstantCode text start policy)
    (caller : Caller domain v pc p len)
    (hit : AtHandler text domain s start pc v (fetched v p len b (tag::rest)) m (handler b))
    (input : OperandReader (v 12) p len m (tag::rest)) (execute : v 11 = 0)
    (room : (b::tag::rest).length ≤ len) (family : b.toNat / 16 = 13)
    (valid : 56 ≤ tag.toNat ∧ tag.toNat ≤ 62) (indexValue : id.toNat = tag.toNat - 40) :
    ∃ u t a n, Writer domain v u t pc start b id m a ∧
      OperandReader (v 12) p len a rest ∧ Link.AtPC text domain s n writer t a := by
  obtain ⟨_, _, r⟩ := constant.read
  obtain ⟨z, same, data, _, h, frame, dst, _, machine, index, mode, selected⟩ :=
    constant.readID caller hit input execute room family (by omega)
  rw [specIndex, if_pos valid.1, ← indexValue] at index
  rw [if_pos valid] at selected
  let u := put (Constant.initialArgs rv h) 1 (address (start+375))
  have held : Frame domain v pc u z := by
    unfold u Constant.initialArgs
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have setup := r.code.initial rv h
  rw [Replay.direct_call r.code.call] at setup
  have image := r.leaf.toImage
  have call := selected.then_tail image (by decide) setup
  have guard := r.code.modeTest u
  have isExec : u 13 = 0 := by change rv.plus (h 8) 0 = 0; rw [mode]; rfl
  rw [if_pos isExec] at guard
  have first := call.then_tail image (by decide) guard
  obtain ⟨nested, more, pushed⟩ := layout.push code.push image first held caller same data
  let a := layout.saved v u z
  let pushedRegs := put u 2 (layout.bottom v)
  have last := pushed.then_tail image (by decide) (code.setup rv pushedRegs)
  have done := last.then_tail image (by decide) (Replay.direct_call code.call _)
  let t := put (args rv pushedRegs) 1 (address (start+6501))
  have saved : Nested layout domain v pc u m t a := by
    unfold t args
    iterate 9 refine Nested.write ?_ _ _ (by decide)
    exact nested
  have ptr : t 12 = pointer id := by
    rw [show t 12 = args rv pushedRegs 12 from if_neg (by decide : (12:Nat) ≠ 1)]
    exact pointer_eq (t := pushedRegs) (id := id) index (by omega)
  refine ⟨u, t, a, _, ⟨saved, rfl, rfl, ?_, ?_, ptr,
    rfl⟩, more, done⟩
  · exact machine
  change rv.plus (h 13) 0 = _
  rw [dst, show lo b = b.toNat % 16 from Nat.and_two_pow_sub_one_eq_mod _ 4]
  exact Nat.mod_eq_of_lt (by omega)

theorem Writer.fits (h : Writer domain v u t pc start b id m a) (caller : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel writer t a) : ∀ i, t i < 2^64 := by
  obtain ⟨_, _, ready, _⟩ := hit
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
    change word.toNat = t (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]; exact word.isLt
  have quiet : volatile i = false := by simp [volatile]; omega
  rw [h.fixed i quiet (by omega) (by simp [layout]; omega),
    h.outer.fixed i quiet (by omega) (by simp [slots]; omega)]
  exact caller.fits i

theorem Writer.finish {z : RAM} (h : Writer domain v u t pc start b id m a)
    (code : Code (loadLinked text 0) start writer)
    (constant : ConstantCode text start policy)
    (caller : Caller domain v pc p len)
    (kept : Preserved t w) (same : ∀ i, t 2 ≤ i → i < v 2 → z i = a i)
    (hit : Link.AtPC text domain s fuel (start+6501) w z) :
    ∃ n r, Frame domain v pc r z ∧ r 10 = w 10 ∧
      Link.AtPC text domain s n (start+154) r z := by
  obtain ⟨_, _, r⟩ := constant.read
  have := h.outer.sp
  have := caller.top
  have depth : layout.bottom v + 16 = base v := layout.top caller
  have sp := h.sp
  have n : Nested layout domain v pc u z t z := by
    refine ⟨h.outer.keep (.refl _) (fun i lo hi => same i (by omega) (by omega)),
      fun _ _ _ => rfl, h.sp, h.fixed, ?_⟩
    intro x mem
    have bound : x.2 + 8 ≤ 16 := (layout.bounds x mem).2
    exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans (h.saved x mem)
  obtain ⟨_, _, _, frame, status, back⟩ :=
    (n.resume kept).finish caller r.leaf.toImage code.pop hit h.resume
  exact ⟨_, _, frame, status, back.then_tail r.leaf.toImage (by decide) (r.code.back _)⟩

end InitialState

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
