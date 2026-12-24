import WalkReturn
import Link.Rodata

/-! Jump-table dispatch for the 0x5 group in scan mode. The
indirect jump uses a sign-extended word from the linked data. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def bucket (op : Alu) (w : Registers) :=
  put (put w 7 (op.plus (w 14) (2^64-2))) 28 (op.plus 0 13)

def target (op : Alu) (w : Registers) (dest : Nat) :=
  let offset := op.left (w 7) 2
  let t := put (put w 7 offset) 28 0x1b000
  let base := op.plus 0x1b000 0x78
  let t := put (put t 28 base) 7 (op.plus base offset)
  put t 7 (op.signed 32 dest)

structure Dispatch (code : List Insn) (start : Nat) : Prop where
  pooled : ∀ w, runSegment code rv 1 (start+63) w =
    if w 7 = 0 then .tail (address (start+115)) w else .tail (address (start+64)) w
  success : ∀ op w, runSegment code op 2 (start+64) w =
    let t := put w 10 (op.plus 0 80)
    if w 15 = op.plus 0 80 then .tail (address (start+115)) t else .tail (address (start+66)) t
  marker : ∀ op w, runSegment code op 3 (start+66) w =
    let t := put (put w 7 (op.plus 0 207)) 10 (op.plus 0 2)
    if w 15 = op.plus 0 207 then .tail (address (start+161)) t else .tail (address (start+69)) t
  index : ∀ op w, runSegment code op 3 (start+69) w =
    let t := bucket op w
    if t 28 < t 7 then .tail (address (start+206)) t else .tail (address (start+72)) t
  jump : ∀ op w, runSegment code op 6 (start+72) w =
    .read 4 (op.plus (op.plus (op.plus 0x1b000 0x78) (op.left (w 7) 2)) 0) fun dest =>
      let t := target op w dest
      dispatch code.length (jalrTarget (t 7) 0) t (runSegment code op 0)
  group : ∀ op w, runSegment code op 2 (start+226) w =
    let t := put w 10 (op.plus 0 83)
    if w 15 ≠ op.plus 0 83 then .tail (address (start+357)) t else .tail (address (start+228)) t

structure Jump (domain : Nat → Prop) (start : Nat) (m : RAM) : Prop where
  mapped : Mapped domain 4 0x1b084
  value : readLE m 4 0x1b084 = address (start+226)
  positive : address (start+226) < 2^31

theorem Jump.of_rodata {domain : Nat → Prop} {m : RAM} {start : Nat} {bytes : List Nat}
    (rom : Link.Rodata domain 0x1b078 bytes m) (within : 12+4 ≤ bytes.length)
    (word : readLE (Link.dataBytes bytes) 4 12 = address (start+226))
    (fits : address (start+226) < 2^31) : Jump domain start m := by
  obtain ⟨mapped, value⟩ := rom.load within
  exact ⟨mapped, value.trans word, fits⟩

def routed (start : Nat) (w : Registers) :=
  put (put (put w 28 0x1b078) 7 (address (start+226))) 10 83

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {start fuel : Nat}
  {w : Registers} {m : RAM} {header : UInt8}

private theorem Dispatch.indirect (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+72) w m)
    (index : w 7 = 3) (data : Jump domain start m) :
    Link.AtPC text domain s (fuel+6) (start+226) (target rv w (address (start+226))) m := by
  apply hit.then_segment image (by decide)
  rw [code.jump, index]
  refine Link.Reaches.load data.mapped data.value ?_
  have go : target rv w (address (start+226)) 7 = address (start+226) :=
    if_pos data.positive
  dsimp only
  rw [go, target_aligned (by have := data.positive; omega) (by unfold address origin; omega),
    dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

private theorem routed_eq (op : Alu) (a : op.plus 0 83 = 83)
    (b : op.plus 0x1b000 0x78 = 0x1b078)
    (dest : op.signed 32 (address (start+226)) = address (start+226)) :
    let u := put (put (put w 10 80) 7 207) 10 2
    let z := target op (bucket op u) (address (start+226))
    put z 10 (op.plus 0 83) = routed start w := by
  dsimp only
  funext i
  simp only [target, bucket, put, dest, routed, a, b]
  by_cases x : i = 10
  · subst i; rfl
  by_cases y : i = 7
  · subst i; rfl
  by_cases z : i = 28
  · subst i; rfl
  simp only [x, y, z, ↓reduceIte]

private theorem Dispatch.first (code : Dispatch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+63) w m) (pool : w 7 ≠ 0)
    (skip : w 15 ≠ 80 ∧ w 15 ≠ 207 ∧ w 15 ≠ 83) :
    Link.AtPC text domain s (fuel+6) (start+69) (put (put (put w 10 80) 7 207) 10 2) m := by
  have test := code.pooled w
  rw [if_neg pool] at test
  have a := hit.then_tail image (by decide) test
  have pass := code.success rv w
  dsimp only at pass
  rw [if_neg (show w 15 ≠ rv.plus 0 80 from skip.1)] at pass
  rw [show rv.plus 0 80 = 80 by decide] at pass
  have b := a.then_tail image (by decide) pass
  have next := code.marker rv (put w 10 80)
  dsimp only at next
  rw [if_neg (show put w 10 80 15 ≠ rv.plus 0 207 from skip.2.1)] at next
  rw [show rv.plus 0 207 = 207 by decide, show rv.plus 0 2 = 2 by decide] at next
  exact b.then_tail image (by decide) next

private theorem Dispatch.select (code : Dispatch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+69) w m) (hi : w 14 = 5)
    (data : Jump domain start m) :
    Link.AtPC text domain s (fuel+9) (start+226)
      (target rv (bucket rv w) (address (start+226))) m := by
  have vals (op : Alu) : bucket op w 7 = op.plus (w 14) (2^64-2) ∧
      bucket op w 28 = op.plus 0 13 := ⟨rfl, rfl⟩
  have ix : bucket rv w 7 = 3 := by
    rw [(vals rv).1, hi]; decide
  have bounds := code.index rv w
  dsimp only at bounds
  rw [if_neg (show ¬ bucket rv w 28 < bucket rv w 7 by rw [ix, (vals rv).2]; decide)] at bounds
  have d := hit.then_tail image (by decide) bounds
  exact code.indirect image d ix data

private theorem Dispatch.finish (code : Dispatch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+226) w m) (skip : w 15 ≠ 83) :
    Link.AtPC text domain s (fuel+2) (start+357) (put w 10 (rv.plus 0 83)) m := by
  have group := code.group rv w
  dsimp only at group
  rw [if_pos (show w 15 ≠ rv.plus 0 83 from skip)] at group
  exact hit.then_tail image (by decide) group

theorem Dispatch.route (code : Dispatch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+63) w m)
    (pool : w 7 ≠ 0) (hi : w 14 = 5) (hdr : w 15 = header.toNat)
    (kind : header = 0x5c ∨ header = 0x5d ∨ header = 0x5e)
    (data : Jump domain start m) :
    Link.AtPC text domain s (fuel+17) (start+357) (routed start w) m := by
  have skip : w 15 ≠ 80 ∧ w 15 ≠ 207 ∧ w 15 ≠ 83 := by
    rw [hdr]
    rcases kind with rfl | rfl | rfl <;> decide
  have c := code.first image hit pool skip
  have e := code.select image c hi data
  have done := code.finish image e skip.2.2
  have eq := routed_eq (w := w) rv (start := start) (by decide) (by decide)
    (show rv.signed 32 (address (start+226)) = address (start+226) from if_pos data.positive)
  dsimp only at eq
  rw [eq] at done
  exact done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
