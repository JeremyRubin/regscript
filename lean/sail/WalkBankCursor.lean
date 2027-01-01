import WalkBankRead

/-! Connect the cursor count and table bytes to the directory. During
  preflight a null age pointer bypasses the mutable age table entirely. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Bank

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start site byte take word cursor fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs banks wire : List UInt8} {b k age : UInt8}
  {d id dst selector arg : Nat}
  {slot offset next resultPC : Nat} {tail : Option Bytes}

structure Cell (domain : Nat → Prop) (v : Registers) (m : RAM) (size ptr value : Nat) : Prop where
  fits : ptr+size ≤ 2^64
  mapped : Mapped domain size ptr
  stack : ptr+size ≤ v 2-4000 ∨ v 2 ≤ ptr
  reader : ptr+size ≤ v 12+16 ∨ v 12+24 ≤ ptr
  value : readLE m size ptr = value

structure Bindings (domain : Nat → Prop) (v : Registers) (m : RAM) (d : Nat) (banks : Bytes) : Prop where
  pool : Cell domain v m 8 (v 10+344) d
  size : Cell domain v m 4 (d+1552) banks.length
  small : banks.length ≤ 255
  slot : ∀ i (inside : i < banks.length), Cell domain v m 1 (d + i + 1592) banks[i].toNat

theorem Cell.read {size ptr value : Nat} (f : Cell domain v m size ptr value)
    (same : Outside v a m) : readLE a size ptr = value :=
  (read_same _ _ fun i lo hi => same i (by have := f.stack; omega)
    (by have := f.reader; omega)).trans f.value

theorem Reader.miss (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (cursor+39) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+463))
    (back : w 1 = address (site+61)) :
    Step text domain s v pc p len m wire none := by
  obtain ⟨_, code⟩ := r.cursor
  have ret := code.failure w
  rw [back, target_aligned r.relative.room (by unfold address origin; omega), dispatch_zero] at ret
  have step := hit.then_tail r.exit_.image (by decide) ret
  have test := r.relative.status (put w 10 0)
  rw [if_pos (show put w 10 0 10 = 0 from rfl)] at test
  exact r.finish h (step.then_tail r.exit_.image (by decide) test)
    (n.write 10 0 (by decide)) link rfl

private theorem twice (small : banks.length ≤ 255) :
    rv.leftWord (rv.signed 32 banks.length) 1 = 2*banks.length :=
  (show ∀ i : Fin 256, rv.leftWord (rv.signed 32 i.val) 1 = 2 * i.val by decide +kernel)
    ⟨banks.length, by omega⟩

theorem Reader.count (r : Reader text start site byte take word cursor)
    (hit : Link.AtPC text domain s fuel cursor w a)
    (n : Nested layout domain v pc u m w a) (fields : Bindings domain v m d banks)
    (pool : w 10 = d) (src : w 11 = rv.signed 32 selector) (nz : selector ≠ 0) :
    let t := Batch.boundRegs rv w banks.length
    Nested layout domain v pc u m t a ∧ t 15 = d ∧ Link.AtPC text domain s (fuel+5)
      (if selector ≤ 2*banks.length then cursor+5 else cursor+39) t a := by
  intro t
  obtain ⟨_, code⟩ := r.cursor
  have nonzero : w 11 ≠ 0 := by
    rw [src]; change sx 32 selector ≠ 0
    unfold sx
    split <;> omega
  have test := code.nonzero w
  rw [if_neg nonzero] at test
  have next := hit.then_tail r.exit_.image (by decide) test
  have := fields.size.fits
  refine ⟨?_, ?_, ?_⟩
  · unfold t Batch.boundRegs
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  · change rv.plus (w 10) 0 = d
    rw [pool]; exact Nat.mod_eq_of_lt (by omega)
  apply next.then_segment r.exit_.image (k := 4) (by decide)
  have := fields.size.fits
  rw [code.bound, pool, show rv.plus d 1552 = d+1552 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load fields.size.mapped (fields.size.read n.same) ?_
  dsimp only
  have limit : t 10 = 2*banks.length := twice fields.small
  have ok : t 10 < w 11 ↔ ¬ selector ≤ 2*banks.length := by
    have := fields.small
    rw [limit, src]
    change 2*banks.length < sx 32 selector ↔ _
    unfold sx
    split <;> omega
  unfold t at ok
  by_cases valid : selector ≤ 2*banks.length
  · rw [if_neg (mt ok.mp (fun e => e valid)), if_pos valid]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (ok.mpr valid), if_neg valid]
  exact Link.Reaches.tail _ _ _ _

private theorem index (nz : selector ≠ 0) (small : selector ≤ 510) :
    rv.shift (rv.plus (rv.signed 32 selector) (2^64-1)) 1 = (selector-1)/2 :=
  (show ∀ i : Fin 511, i.val ≠ 0 →
      rv.shift (rv.plus (rv.signed 32 i.val) (2^64-1)) 1 = (i.val-1)/2 by decide +kernel)
    ⟨selector, by omega⟩ nz

theorem Reader.bind (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (cursor+5) w a)
    (n : Nested layout domain v pc u m w a) (fields : Bindings domain v m d banks)
    (pool : w 15 = d) (src : w 11 = rv.signed 32 selector)
    (out : w 13 = layout.bottom v+4) (skip : w 14 = 0) (back : w 1 = address (site+61))
    (nz : selector ≠ 0) (valid : selector ≤ 2*banks.length)
    (found : banks[(selector-1)/2]? = some b) :
    let z := storeLE a 4 (layout.bottom v+4) b.toNat
    ∃ t, Nested layout domain v pc u m t z ∧
      Link.AtPC text domain s (fuel+9) (site+62) t z := by
  obtain ⟨_, code⟩ := r.cursor
  let i := (selector-1)/2
  have inside : i < banks.length := by unfold i; omega
  have slot := fields.slot i inside
  have value : readLE a 1 (d + i + 1592) = b.toNat := by
    rw [slot.read n.same, show banks[i] = b from Option.some.inj
      ((List.getElem?_eq_getElem inside).symm.trans found)]
  let t := put (put (Batch.slotRegs rv w) 17 b.toNat) 10 (rv.plus 0 1)
  have live : Nested layout domain v pc u m t a := by
    unfold t Batch.slotRegs
    iterate 5 refine Nested.write ?_ _ _ (by decide)
    exact n
  have := slot.fits
  have := fields.small
  have := (scratch h).2.2
  have addr : Batch.slotRegs rv w 10 = d + i := by
    have eq (op : Alu) : Batch.slotRegs op w 10 =
        op.plus (w 15) (op.shift (op.plus (w 11) (2^64-1)) 1) := rfl
    rw [eq, pool, src, index nz (by omega)]
    exact Nat.mod_eq_of_lt (by change d + i < 2^64; omega)
  have low : rv.low b.toNat = b.toNat := Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)
  have next : Link.AtPC text domain s (fuel+7) (cursor+40) t
      (storeLE a 4 (layout.bottom v+4) b.toNat) := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [code.bind]
    dsimp only
    rw [addr, out,
      show rv.plus (d + i) 1592 = d + i + 1592 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (layout.bottom v+4) 0 = layout.bottom v+4 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load slot.mapped value ?_
    rw [if_pos skip]
    exact Link.Reaches.store low (Link.Reaches.tail _ _ t _)
  have ret := code.success t
  have ra : t 1 = address (site+61) := back
  rw [ra, target_aligned r.relative.room (by unfold address origin; omega), dispatch_zero] at ret
  have test := r.relative.status t
  rw [if_neg (show t 10 ≠ 0 from by change (1 : Nat) ≠ 0; decide)] at test
  have backAt := next.then_tail r.exit_.image (by decide) ret
  exact ⟨t, live.store h (layout.inner h (by decide) (by decide)) _,
    backAt.then_tail r.exit_.image (by decide) test⟩

end Bank

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
