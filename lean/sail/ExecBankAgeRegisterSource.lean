import ExecBankAgeRegisterCode
import ExecBankResidentCode
import SourceBorrow

/-! A register selector has the form 192 + i. The RV64 word
  shift uses its low five bits, which select the clean slot i. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel p len id op pool reg workspace width : Nat}
  {tag : UInt8} {xs : Bytes}

structure RegisterSource (domain : Nat → Prop) (v : Registers) (m : RAM)
    (pool reg : Nat) (xs : Bytes) : Prop where
  room : pool+1876 ≤ 2^64
  flags : Mapped domain 2 (pool+1874)
  clean : (readLE m 2 (pool+1874)).testBit reg = false
  resident : ∃ workspace width,
    let p := CellWrite.residentPtr workspace width reg
    SourceOp.Workspace domain m (v 10) workspace width ∧
    readLE m 2 (workspace+2016+2 * reg) = xs.length ∧ xs.length ≤ width ∧
    SourceOp.Borrow domain m p xs ∧ (p+xs.length ≤ base v ∨ v 2 ≤ p)

private theorem RegisterSource.flagEq
    (source : RegisterSource domain v m pool (tag.toNat-192) xs)
    (range : 192 ≤ tag.toNat ∧ tag.toNat < 207) :
    rv.mask (rv.shift (readLE m 2 (pool+1874)) tag.toNat) 1 = 0 := by
  let flags := readLE m 2 (pool+1874)
  have bound : flags < 65536 := read_fits _ _ _
  have := Nat.shiftRight_le flags (tag.toNat-192)
  change (srlw flags tag.toNat &&& 1) = 0
  rw [srlw, Nat.mod_eq_of_lt (show flags < 2^32 by omega),
    show tag.toNat % 32 = tag.toNat-192 by omega, sx, if_pos (by omega), Nat.and_one_is_mod]
  have bit := Nat.testBit_shiftRight (i := tag.toNat-192) (j := 0) flags
  have clean : flags.testBit (tag.toNat-192) = false := source.clean
  rw [Nat.testBit_zero, Nat.add_zero,clean] at bit
  rw [decide_eq_false_iff_not] at bit
  omega

theorem RegisterCode.ordinary (code : RegisterCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+364) w m)
    (data : Live domain v w pc m id op pool) (operand : w 12 = tag.toNat)
    (index : w 14 = tag.toNat-192) (range : 192 ≤ tag.toNat ∧ tag.toNat < 207)
    (source : RegisterSource domain v m pool (tag.toNat-192) xs) :
    ∃ t, Live domain v t pc m id op pool ∧ t 14 = tag.toNat-192 ∧
      Link.AtPC text domain s (fuel+4) (start+436) t m := by
  have := source.room
  let flags := readLE m 2 (pool+1874)
  let t := flag rv w flags
  have bit : t 11 = 0 := by
    change rv.mask (rv.shift flags (w 12)) 1 = 0
    rw [operand]
    exact source.flagEq range
  refine ⟨t,?_,index,?_⟩
  · unfold t flag
    iterate 3 refine Live.put ?_ _ _ (by decide)
    exact data
  apply hit.then_segment image (by decide)
  rw [code.clean,data.deques,show rv.plus pool 1874 = pool+1874 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load source.flags (show readLE m 2 (pool+1874) = flags from rfl) ?_
  change Link.Reaches _ (if t 11 = 0 then _ else _) _ _
  rw [if_pos bit]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
