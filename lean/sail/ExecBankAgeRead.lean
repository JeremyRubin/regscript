import ExecBankAgeCode
import RegScript.RV.Verifier.OperandReader

/-! Advance the inline reader and classify the first age byte. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word pc fuel p len id op pool value : Nat}
  {tag upper : UInt8} {bs rest : Bytes}

structure Tag (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (id op pool p len pos : Nat) (tag : UInt8) : Prop extends Active domain v w pc m id op pool where
  value : w 12 = tag.toNat
  before : w 14 + 1 = pos
  limit : w 15 = len
  ptr : w 16 = p
  after : w 17 = pos

theorem Code.read
    (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+24) w m)
    (active : Active domain v w pc m id op pool)
    (above : v 2 ≤ v 11) (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (tag::bs)) :
    let a := OperandReader.advance (v 11) len (tag::bs) 1 m
    ∃ t, Tag domain v t pc a id op pool p len (len-bs.length) tag ∧
      Link.AtPC text domain s (fuel+3+7) (start+(if tag.toNat < 64 then 34 else 182)) t a := by
  let pos := len-(tag::bs).length
  let t := put (put w 15 len) 14 pos
  have left := input.remaining
  have := input.fits
  have := input.room
  have := input.range
  have apart := input.separate
  have earlier : pos < len := by unfold pos; simp only [List.length_cons] at *; omega
  have next : Link.AtPC text domain s (fuel+3) (start+27) t m := by
    apply hit.then_segment image (by decide)
    rw [code.check, active.reader,
      show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) input.pos ?_
    dsimp only
    rw [if_neg (Nat.ne_of_lt earlier)]
    exact Link.Reaches.tail _ _ _ _
  let u := readTag rv t p tag.toNat
  have inc : rv.plus pos 1 = pos+1 := Nat.mod_eq_of_lt (by omega)
  have delta : pos+1 = len-bs.length := by unfold pos; simp only [List.length_cons] at *; omega
  refine ⟨u, ⟨⟨⟨?_, active.machine, active.reader, active.dst, active.bank, active.index⟩,
    active.deques⟩, rfl, delta, rfl, rfl, inc.trans delta⟩, ?_⟩
  · unfold u readTag t
    iterate 7 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame.keep (fun _ _ => rfl) (fun i _ _ => store_outside _ _ _ _ _ (by omega))
  apply next.then_segment image (by decide)
  rw [code.tag, show t 11 = v 11 from active.reader, show t 14 = pos from rfl,
    show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega), inc]
  refine Link.Reaches.load (fun i lo hi => mapped i lo (by omega)) input.data ?_
  refine Link.Reaches.store rfl ?_
  rw [show rv.plus p pos = p+pos from Nat.mod_eq_of_lt (by omega),
    show rv.plus (p+pos) 0 = p+pos from Nat.mod_eq_of_lt (by omega)]
  have byte : readLE (OperandReader.advance (v 11) len (tag::bs) 1 m) 1 (p+pos) = tag.toNat :=
    (read_disjoint _ _ _ _ _ _ (by omega)).trans input.head
  refine Link.Reaches.load (fun i lo hi => wire i (by omega) (by omega)) byte ?_
  dsimp only
  rw [show readTag rv t p tag.toNat 5 = 63 from rfl, show readTag rv t p tag.toNat 12 = tag.toNat from rfl]
  split <;> split <;> first | exact Link.Reaches.tail _ _ _ _ | omega

theorem Code.more {pos : Nat}
    (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+182) w m)
    (data : Tag domain v w pc m id op pool p len pos tag) :
    ∃ t, Tag domain v t pc m id op pool p len pos tag ∧
      Link.AtPC text domain s (fuel+3)
        (start+(if 240 ≤ tag.toNat ∧ tag.toNat ≤ 247 then 185 else 231)) t m := by
  let t := put (put w 5 (rv.mask (w 12) 248)) 6 (rv.plus 0 240)
  have mask : t 5 = t 6 ↔ 240 ≤ tag.toNat ∧ tag.toNat ≤ 247 := by
    change rv.mask (w 12) 248 = rv.plus 0 240 ↔ _
    rw [data.value]
    exact (show ∀ i : Fin 256, rv.mask i.val 248 = rv.plus 0 240 ↔
      240 ≤ i.val ∧ i.val ≤ 247 by decide +kernel) tag.toFin
  refine ⟨t, ⟨⟨⟨(data.toFrame.put 5 _ (by decide)).put 6 _ (by decide),
    data.machine, data.reader, data.dst, data.bank, data.index⟩, data.deques⟩,
    data.value, data.before, data.limit, data.ptr, data.after⟩, ?_⟩
  apply hit.then_tail image (by decide)
  rw [code.mask]
  dsimp only
  by_cases eq : t 5 = t 6
  · rw [if_pos (mask.mp eq)]
    erw [if_neg (show ¬ t 5 ≠ t 6 from fun ne => ne eq)]
  rw [if_neg (mt mask.mpr eq)]
  erw [if_pos eq]

theorem Code.special
    (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+231) w m)
    (active : Active domain v w pc m id op pool) (value : w 12 = tag.toNat) :
    ∃ t n, Active domain v t pc m id op pool ∧ t 12 = tag.toNat ∧
      Link.AtPC text domain s n
        (start+(if tag.toNat = 255 then 317 else if tag.toNat = 248 then 235 else 361)) t m := by
  let t := put w 14 (rv.plus 0 255)
  have one := code.word rv w
  dsimp only at one
  rw [show put w 14 (rv.plus 0 255) 12 = tag.toNat from value, show put w 14 (rv.plus 0 255) 14 = 255 from rfl] at one
  have next : Active domain v t pc m id op pool :=
    ⟨⟨active.toFrame.put 14 _ (by decide), active.machine, active.reader, active.dst, active.bank,
      active.index⟩, active.deques⟩
  by_cases top : tag.toNat = 255
  · rw [if_pos top] at one ⊢
    exact ⟨t, _, next, value, hit.then_tail image (by decide) one⟩
  rw [if_neg top] at one ⊢
  let u := put t 14 (rv.plus 0 248)
  have two := code.cursor rv t
  dsimp only at two
  rw [show put t 14 (rv.plus 0 248) 12 = tag.toNat from value, show put t 14 (rv.plus 0 248) 14 = 248 from rfl] at two
  have kept : Active domain v u pc m id op pool :=
    ⟨⟨next.toFrame.put 14 _ (by decide), next.machine, next.reader, next.dst, next.bank,
      next.index⟩, next.deques⟩
  by_cases cursor : tag.toNat = 248
  · rw [if_neg (show ¬ tag.toNat ≠ 248 from fun ne => ne cursor)] at two
    rw [if_pos cursor]
    exact ⟨u, _, kept, value, (hit.then_tail image (by decide) one).then_tail image (by decide) two⟩
  rw [if_pos cursor] at two
  rw [if_neg cursor]
  exact ⟨u, _, kept, value, (hit.then_tail image (by decide) one).then_tail image (by decide) two⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
