import WalkConstant
import WalkExecMoveCall

/-! A paid constant first peeks at its tag. A literal hands the entire
  field to policy kind zero. Only the escaped ID consumes the tag in
  the walker. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def constantArgs (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 19) 0)) 11 (op.plus (w 12) 0)
  put t 12 (op.plus 0 0)

structure ConstantCode (text : List Nat) (start policy : Nat) : Prop where
  read : ∃ compact take, Constant.Reader text start compact take
  literal : ∀ op w, runSegment (loadLinked text 0) op 3 (start+358) w =
    .tail (address (start+361)) (constantArgs op w)
  call : Replay.callTarget (loadLinked text 0) (start+361) = some (address policy)
  bound : ∀ op w, runSegment (loadLinked text 0) op 2 (start+416) w =
    let t := put w 11 (op.plus 0 6)
    if op.plus 0 6 < w 12 then .tail (address (start+144)) t
    else .tail (address (start+418)) t

structure ConstantTag (domain : Nat → Prop) (v w : Registers) (pc pos : Nat)
    (b : UInt8) (m : RAM) : Prop extends Frame domain v pc w m where
  dst : w 13 = lo b
  mode : w 8 = 0
  reader : w 12 = v 12
  header : w 16 = pos
  machine : w 19 = v 10

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc p len start policy pos fuel : Nat} {b tag : UInt8} {bs : List UInt8}

theorem ConstantCode.peek (code : ConstantCode text start policy)
    (hit : AtHandler text domain s start pc v (fetched v p len b (tag::bs)) m (handler b))
    (caller : Caller domain v pc p len) (input : OperandReader (v 12) p len m (tag::bs))
    (mode : v 11 = 0) (route : handler b = 87) (family : b.toNat / 16 = 2)
    (size : len = pos+1+(tag::bs).length) :
    ∃ k t, ConstantTag domain v t pc pos b m ∧
      Link.AtPC text domain s k (if tag = 255 then start+340 else start+358) t m := by
  have ne := (no_control (b := b) (by rw [family]; decide)).1
  have ff := no_cf (b := b) (by rw [family]; decide)
  rw [route] at hit
  obtain ⟨_, _, r⟩ := code.read
  obtain ⟨n, w, keep, frame, first⟩ := hit
  obtain ⟨flag, rd, _, dst, mach, _⟩ := keep.fields caller ne (no_extended (by rw [family]; decide) ff)
  unfold fetched prepared at keep
  have ext := no_extended (b := b) (by rw [family]; decide) ff
  have nibble : hi b = 2 := by exact (Nat.shiftRight_eq_div_pow _ 4).trans family
  rw [if_neg ne, if_neg ext, if_neg (by omega)] at keep
  have ptr : w 5 = p := keep 5 (by decide) (by omega) (by omega)
  have cursor : w 16 = pos := by
    rw [keep 16 (by decide) (by omega) (by omega)]
    change len-(b::tag::bs).length = pos
    rw [List.length_cons]; omega
  have next : w 6 = len-(tag::bs).length := by
    rw [keep 6 (by decide) (by omega) (by omega)]
    change len-(b::tag::bs).length+1 = _
    rw [List.length_cons]; omega
  have last : w 17 = len := keep 17 (by decide) (by omega) (by omega)
  have active : len-(tag::bs).length < len := by rw [List.length_cons] at *; omega
  have test := r.code.empty w
  rw [next, last, if_pos (by omega)] at test
  have load := first.then_tail r.leaf.toImage (by decide) test
  let t := Constant.peek rv w tag.toNat
  have selected : Link.AtPC text domain s (n+1+4)
      (if tag = 255 then start+340 else start+263) t m := by
    have := input.range
    apply load.then_segment r.leaf.toImage (by decide)
    rw [r.code.peek, ptr, next,
      show rv.plus p (len-(tag::bs).length) = p+(len-(tag::bs).length)
        from Nat.mod_eq_of_lt (by omega),
      show rv.plus (p+(len-(tag::bs).length)) 0 = p+(len-(tag::bs).length)
        from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => caller.program i (by omega) (by omega)) input.head ?_
    dsimp only
    have iff : tag.toNat = rv.plus 0 255 ↔ tag = 255 := by
      change tag.toNat = (255 : UInt8).toNat ↔ _
      exact UInt8.toNat_inj
    by_cases eq : tag = 255
    · rw [if_pos (iff.mpr eq), if_pos eq]; exact Link.Reaches.tail _ _ _ _
    rw [if_neg (mt iff.mp eq), if_neg eq]; exact Link.Reaches.tail _ _ _ _
  have live : ConstantTag domain v t pc pos b m := by
    refine ⟨?_, dst, flag.trans mode, rd, cursor, mach⟩
    unfold t Constant.peek
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  by_cases escape : tag = 255
  · rw [if_pos escape] at selected ⊢
    exact ⟨_, t, live, selected⟩
  rw [if_neg escape] at selected ⊢
  have check := r.code.mode t
  rw [if_pos live.mode] at check
  exact ⟨_, t, live, selected.then_tail r.leaf.toImage (by decide) check⟩

theorem ConstantCode.plain (code : ConstantCode text start policy)
    (caller : Caller domain v pc p len) (tag : ConstantTag domain v w pc pos b m)
    (hit : Link.AtPC text domain s fuel (start+358) w m) :
    ∃ k t, PackedCall domain v t pc (start+363) b 0 m ∧ Link.AtPC text domain s k policy t m := by
  obtain ⟨_, _, r⟩ := code.read
  have setup := hit.then_tail r.leaf.toImage (by decide) (code.literal rv w)
  have frame : Frame domain v pc (constantArgs rv w) m := by
    unfold constantArgs
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact tag.toFrame
  refine PackedCall.invoke r.leaf.toImage code.call caller frame ?_ ?_ rfl tag.dst setup
  · change rv.plus (w 19) 0 = _
    rw [tag.machine]
    exact Nat.mod_eq_of_lt (caller.fits 10)
  change rv.plus (w 12) 0 = _
  rw [tag.reader]
  exact Nat.mod_eq_of_lt (caller.fits 12)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
