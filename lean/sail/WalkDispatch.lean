import WalkReturn
import Link.Rodata

/-! Jump-table dispatch for packed instructions. The
indirect jump uses a sign-extended word from the linked data. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def splitFamily (op : Alu) (w : Registers) :=
  let t := put w 8 (op.plus (w 11) 0)
  let t := put t 16 (op.right (w 15) 4)
  put (put t 11 (op.plus 0 6)) 13 (op.mask (w 15) 15)

def tested (op : Alu) (w : Registers) :=
  put (splitFamily op w) 11 (op.plus 0 1)

def bucket (op : Alu) (w : Registers) :=
  let t := put w 19 (op.plus (w 10) 0)
  put (put t 10 (op.plus (w 16) (2^64-2))) 11 (op.plus 0 13)

def target (op : Alu) (w : Registers) (dest : Nat) :=
  let offset := op.left (w 10) 2
  let t := put (put w 10 offset) 11 0x1c000
  let base := op.plus 0x1c000 (2^64-864)
  let t := put (put t 11 base) 10 (op.plus base offset)
  put (put t 11 (op.signed 32 dest)) 10 (op.plus 0 2)

structure Dispatch (code : List Insn) (start : Nat) : Prop where
  success : ∀ op w, runSegment code op 2 (start+60) w =
    let t := put w 13 (op.plus 0 80)
    if w 15 ≠ op.plus 0 80 then .tail (address (start+67)) t else .tail (address (start+62)) t
  join : ∀ op w, runSegment code op 5 (start+67) w =
    let t := splitFamily op w
    if t 16 = t 11 then .tail (address (start+149)) t else .tail (address (start+72)) t
  trim : ∀ op w, runSegment code op 2 (start+72) w =
    let t := put w 11 (op.plus 0 95)
    if t 15 = t 11 then .tail (address (start+149)) t else .tail (address (start+74)) t
  loadPath : ∀ op w, runSegment code op 2 (start+74) w =
    let t := put w 11 (op.plus 0 207)
    if t 15 = t 11 then .tail (address (start+149)) t else .tail (address (start+76)) t
  stream : ∀ op w, runSegment code op 2 (start+76) w =
    let t := put w 11 (op.plus 0 1)
    if t 16 = t 11 then .tail (address (start+149)) t else .tail (address (start+78)) t
  index : ∀ op w, runSegment code op 4 (start+78) w =
    let t := bucket op w
    if t 11 < t 10 then .tail (address (start+215)) t else .tail (address (start+82)) t
  jump : ∀ op w, runSegment code op 7 (start+82) w =
    .read 4 (op.plus (op.plus (op.plus 0x1c000 (2^64-864)) (op.left (w 10) 2)) 0) fun dest =>
      let t := target op w dest
      dispatch code.length (jalrTarget (t 11) 0) t (runSegment code op 0)
  group : ∀ op w, runSegment code op 2 (start+179) w =
    let t := put w 10 (op.plus 0 83)
    if w 15 = op.plus 0 83 then .tail (address (start+274)) t else .tail (address (start+181)) t
  schnorr : ∀ op w, runSegment code op 2 (start+181) w =
    let t := put w 10 (op.plus 0 84)
    if w 15 ≠ op.plus 0 84 then .tail (address (start+322)) t else .tail (address (start+183)) t

/-- Relative instruction offsets in the first switch. The guard
limits the index to the high nibble minus two. -/
def destination (i : Fin 14) : Nat :=
  match i.val with
  | 0 => 89
  | 3 => 179
  | 6 => 234
  | 11 => 212
  | 13 => 170
  | 9 => 241
  | _ => 215

def slot (i : Fin 14) := 0x1bca0 + 4 * i.val

structure Jump (domain : Nat → Prop) (start : Nat) (m : RAM) (i : Fin 14) : Prop where
  mapped : Mapped domain 4 (slot i)
  value : readLE m 4 (slot i) = address (start + destination i)
  positive : address (start + destination i) < 2^31

def Table (domain : Nat → Prop) (start : Nat) (m : RAM) :=
  ∀ i, Jump domain start m i

theorem Table.of_rodata {domain : Nat → Prop} {m : RAM} {start : Nat} {bytes : List Nat}
    (rom : Link.Rodata domain 0x1bca0 bytes m) (within : 56 ≤ bytes.length)
    (words : ∀ i : Fin 14, readLE (Link.dataBytes bytes) 4 (4 * i.val) =
      address (start + destination i) ∧ address (start + destination i) < 2^31) :
    Table domain start m := by
  intro i
  obtain ⟨mapped, value⟩ := rom.load (offset := 4 * i.val) (n := 4) (by omega)
  exact ⟨mapped, value.trans (words i).1, (words i).2⟩

def routed (start : Nat) (w : Registers) :=
  put (put (target rv (bucket rv (tested rv w)) (address (start+179))) 10 (rv.plus 0 83)) 10 (rv.plus 0 84)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {start fuel : Nat}
  {w : Registers} {m : RAM} {header : UInt8} {i : Fin 14}

private theorem Dispatch.indirect (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+82) w m)
    (index : w 10 = i.val) (data : Jump domain start m i) :
    Link.AtPC text domain s (fuel+7) (start + destination i)
      (target rv w (address (start + destination i))) m := by
  have addr : ∀ j : Fin 14,
      rv.plus (rv.plus (rv.plus 0x1c000 (2^64-864)) (rv.left j.val 2)) 0 = slot j := by
    decide +kernel
  apply hit.then_segment image (by decide)
  rw [code.jump, index, addr]
  refine Link.Reaches.load data.mapped data.value ?_
  have go : target rv w (address (start + destination i)) 11 = address (start + destination i) :=
    if_pos data.positive
  dsimp only
  rw [go, target_aligned (by have := data.positive; omega) (by unfold address origin; omega),
    dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

theorem Dispatch.first (code : Dispatch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+60) w m)
    (skip : w 15 ≠ 80 ∧ rv.right (w 15) 4 ≠ 6 ∧ w 15 ≠ 95 ∧ w 15 ≠ 207 ∧ rv.right (w 15) 4 ≠ 1) :
    Link.AtPC text domain s (fuel+13) (start+78) (tested rv w) m := by
  have pass := code.success rv w
  dsimp only at pass
  rw [if_pos (show w 15 ≠ rv.plus 0 80 from skip.1)] at pass
  have b := hit.then_tail image (by decide) pass
  let t := splitFamily rv (put w 13 (rv.plus 0 80))
  have j := code.join rv (put w 13 (rv.plus 0 80))
  dsimp only at j
  rw [if_neg (show t 16 ≠ t 11 from skip.2.1)] at j
  have c := b.then_tail image (by decide) j
  let u := put t 11 (rv.plus 0 95)
  have tr := code.trim rv t
  dsimp only at tr
  rw [if_neg (show u 15 ≠ u 11 from skip.2.2.1)] at tr
  have d := c.then_tail image (by decide) tr
  let x := put u 11 (rv.plus 0 207)
  have ld := code.loadPath rv u
  dsimp only at ld
  rw [if_neg (show x 15 ≠ x 11 from skip.2.2.2.1)] at ld
  have e := d.then_tail image (by decide) ld
  let y := put x 11 (rv.plus 0 1)
  have st := code.stream rv x
  dsimp only at st
  rw [if_neg (show y 16 ≠ y 11 from skip.2.2.2.2)] at st
  have same : y = tested rv w := by
    funext i
    by_cases h : i = 11 <;> by_cases k : i = 13 <;> simp [y,x,u,t,tested,splitFamily,put,h,k]
  rw [← same]
  exact e.then_tail image (by decide) st

theorem Dispatch.select (code : Dispatch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+78) w m) (hi : w 16 = i.val + 2)
    (data : Jump domain start m i) :
    Link.AtPC text domain s (fuel+11) (start + destination i)
      (target rv (bucket rv w) (address (start + destination i))) m := by
  have vals (op : Alu) : bucket op w 10 = op.plus (w 16) (2^64-2) ∧
      bucket op w 11 = op.plus 0 13 := ⟨rfl, rfl⟩
  have ix : bucket rv w 10 = i.val := by
    rw [(vals rv).1, hi]
    exact (show ∀ j : Fin 14, rv.plus (j.val + 2) (2^64-2) = j.val by decide +kernel) i
  have bounds := code.index rv w
  dsimp only at bounds
  rw [if_neg (show ¬ bucket rv w 11 < bucket rv w 10 by
    rw [ix, (vals rv).2, show rv.plus 0 13 = 13 by rfl]; omega)] at bounds
  have d := hit.then_tail image (by decide) bounds
  exact code.indirect image d ix data

private theorem Dispatch.finish (code : Dispatch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+179) w m) (skip : w 15 ≠ 83) (long : w 15 ≠ 84) :
    Link.AtPC text domain s (fuel+4) (start+322)
      (put (put w 10 (rv.plus 0 83)) 10 (rv.plus 0 84)) m := by
  have group := code.group rv w
  dsimp only at group
  rw [if_neg (show w 15 ≠ rv.plus 0 83 from skip)] at group
  have next := hit.then_tail image (by decide) group
  have short := code.schnorr rv (put w 10 (rv.plus 0 83))
  dsimp only at short
  rw [if_pos (show put w 10 (rv.plus 0 83) 15 ≠ rv.plus 0 84 from long)] at short
  exact next.then_tail image (by decide) short

theorem Dispatch.route (code : Dispatch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+60) w m)
    (hi : rv.right (w 15) 4 = 5) (hdr : w 15 = header.toNat)
    (kind : header = 0x5c ∨ header = 0x5d ∨ header = 0x5e)
    (data : Jump domain start m 3) :
    Link.AtPC text domain s (fuel+28) (start+322) (routed start w) m := by
  have skip : w 15 ≠ 80 ∧ rv.right (w 15) 4 ≠ 6 ∧ w 15 ≠ 95 ∧ w 15 ≠ 207 ∧
      rv.right (w 15) 4 ≠ 1 := by
    rw [hdr]
    rcases kind with rfl | rfl | rfl <;> decide
  have c := code.first image hit skip
  have e := code.select (i := 3) image c hi data
  have other : w 15 ≠ 83 := by rw [hdr]; rcases kind with rfl | rfl | rfl <;> decide
  have long : w 15 ≠ 84 := by rw [hdr]; rcases kind with rfl | rfl | rfl <;> decide
  have done := code.finish image e other long
  exact done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
