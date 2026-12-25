import ExecBankAgeRead
import ExecBankAgeStore

/-! The upper byte contributes bits 3..10 of an extended literal age. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word pc fuel p len id op pool value : Nat}
  {tag upper : UInt8} {bs rest : Bytes}

private theorem Code.upperStep
    (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+185) w m)
    (data : Tag domain v w pc m id op pool p len (len-(upper::bs).length) tag)
    (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (upper::bs)) :
    Link.AtPC text domain s (fuel+1+7) (start+193) (readUpper rv w upper.toNat)
      (OperandReader.advance (v 11) len (upper::bs) 1 m) := by
  let pos := len-(upper::bs).length
  let a := OperandReader.advance (v 11) len (upper::bs) 1 m
  let u := readUpper rv w upper.toNat
  have := input.room
  have := input.range
  have := input.fits
  have := input.remaining
  have := input.separate
  have old : w 14+1 = pos := data.before
  have earlier : pos < len := by unfold pos; simp only [List.length_cons] at *; omega
  have branch := code.checkUpper w
  rw [data.after, data.limit, if_neg (Nat.ne_of_lt earlier)] at branch
  have next := hit.then_tail image (by decide) branch
  have add : rv.plus (w 14) 2 = pos+1 := by
    change (w 14 + 2) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact show Link.AtPC text domain s (fuel+1+7) (start+193) u a from by
    apply next.then_segment image (by decide)
    rw [code.upper, data.reader, data.ptr, data.after, add,
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus p pos = p+pos from Nat.mod_eq_of_lt (by omega),
      show rv.plus (p+pos) 0 = p+pos from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl ?_
    refine Link.Reaches.load (fun i lo hi => wire i (by omega) (by omega)) ?_
      (Link.Reaches.tail _ _ _ _)
    exact (read_disjoint _ _ _ _ _ _ (by omega)).trans input.head

private theorem upperLive (w : Registers) (upper : Nat) (data : Live domain v w pc m id op pool) :
    Live domain v (readUpper rv w upper) pc m id op pool := by
  unfold readUpper
  iterate 6 refine Live.put ?_ _ _ (by decide)
  exact data

private theorem upperFields (alu : Alu) (w : Registers) (n : Nat) :
    readUpper alu w n 12 = alu.left (alu.plus (w 12) (2^64-176)) 32 ∧
    readUpper alu w n 11 = alu.left n 3 := ⟨rfl, rfl⟩

private theorem upperValue (w : Registers) (upper : UInt8) (value : w 12 = tag.toNat)
    (range : 240 ≤ tag.toNat ∧ tag.toNat ≤ 247) :
    readUpper rv w upper.toNat 12 = rv.left (64+(tag.toNat-240)) 32 ∧
    readUpper rv w upper.toNat 11 = 8*upper.toNat := by
  obtain ⟨low, high⟩ := upperFields rv w upper.toNat
  rw [low, high, value]
  constructor
  ·
    exact (show ∀ i : Fin 256, 240 ≤ i.val ∧ i.val ≤ 247 →
      rv.left (rv.plus i.val (2^64-176)) 32 = rv.left (64+(i.val-240)) 32
      by decide +kernel) tag.toFin range
  exact (show ∀ i : Fin 256, rv.left i.val 3 = 8* i.val by decide +kernel) upper.toFin

theorem Code.extended
    (code : Code (loadLinked text 0) start)
    (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+185) w m)
    (data : Tag domain v w pc m id op pool p len (len-(upper::bs).length) tag)
    (range : 240 ≤ tag.toNat ∧ tag.toNat ≤ 247)
    (above : v 2 ≤ v 11) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (upper::bs)) :
    Ready text domain s v pc start id op pool (64+(tag.toNat-240)+8*upper.toNat)
      (OperandReader.advance (v 11) len (upper::bs) 1 m) := by
  have step := code.upperStep image hit data wire input
  have := upper.toNat_lt
  obtain ⟨low, high⟩ := upperValue w upper data.value range
  exact write.sum image step
    (upperLive w upper.toNat ((Live.ofActive data.toActive).keep
      (fun i _ _ => store_outside _ _ _ _ i (by omega)))) low high (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
