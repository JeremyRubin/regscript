import ExecBankAgeRegisterCode
import ExecBankResidentCode
import SourceBorrow

/-! A register selector has the form 192 + i. The RV64 word
  shift uses its low five bits, which select slot i. -/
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
  live : ∃ workspace width,
    let p := selected m pool workspace width reg
    SourceOp.Workspace domain m (v 10) workspace width ∧
    Slot domain m pool workspace width reg xs.length ∧
    SourceOp.Borrow domain m p xs ∧ (p+xs.length ≤ base v ∨ v 2 ≤ p)

private theorem shadowFields (alu : Alu) (w : Registers) (shadow len : Nat) :
    let t := shadowIndex alu w shadow
    let u := shadowValue alu 11 15 12 t len
    t 14 = alu.plus shadow (alu.left (w 14) 1) ∧
    u 11 = alu.plus (alu.plus shadow (alu.plus (alu.left (w 14) 9) (alu.left (w 14) 3))) 30 ∧
    u 12 = len := ⟨rfl,rfl,rfl⟩

theorem RegisterCode.readShadow (code : RegisterCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+368) w m)
    (data : Live domain v w pc m id op pool) (index : w 14 = reg) (small : reg < 15)
    (slot : ShadowSlot domain m pool reg len) :
    ∃ t, Live domain v t pc m id op pool ∧
      t 11 = CellWrite.payload (pool+2376) reg ∧ t 12 = len ∧
      Link.AtPC text domain s (fuel+10) (start+480) t m := by
  let r := shadowIndex rv w (pool+2376)
  let t := shadowValue rv 11 15 12 r len
  have := slot.room
  obtain ⟨idx,addr,n⟩ := shadowFields rv w (pool+2376) len
  have offset : rv.plus (r 14) 0 = pool+2376+2*reg := by
    unfold r; rw [idx,index]
    simp only [rv,add,slli,Nat.shiftLeft_eq]; omega
  refine ⟨t,?_,?_,n,?_⟩
  · unfold t r shadowValue shadowIndex
    iterate 9 refine Live.put ?_ _ _ (by decide)
    exact data
  · unfold t r; rw [addr,index]
    have step : rv.plus (rv.left reg 9) (rv.left reg 3) = 520*reg := by
      simp only [rv, add, slli, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (show reg*2^9 < 2^64 by omega), Nat.mod_eq_of_lt (show reg*2^3 < 2^64 by omega)]
      omega
    rw [step]
    simp only [CellWrite.payload, rv, add]
    omega
  apply hit.then_segment image (by decide)
  rw [code.shadow, data.deques, show rv.plus pool 1864 = pool+1864 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load slot.mapped slot.pointer ?_
  change Link.Reaches _ (.read 2 (rv.plus (r 14) 0) _) _ _
  rw [offset]
  exact Link.Reaches.load (fun i lo hi => slot.lengths i (by omega) (by omega)) slot.size
    (.tail _ _ _ _)

theorem RegisterCode.choose (code : RegisterCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+364) w m)
    (data : Live domain v w pc m id op pool) (operand : w 12 = tag.toNat)
    (index : w 14 = tag.toNat-192) (range : 192 ≤ tag.toNat ∧ tag.toNat < 207)
    (source : RegisterSource domain v m pool (tag.toNat-192) xs) :
    ∃ t, Live domain v t pc m id op pool ∧ t 14 = tag.toNat-192 ∧
      Link.AtPC text domain s (fuel+4) (if dirty m pool (tag.toNat-192) then start+368 else start+436) t m := by
  have := source.room
  let flags := readLE m 2 (pool+1874)
  let t := flag rv w flags
  have bit : t 11 = (dirty m pool (tag.toNat-192)).toNat := by
    change rv.mask (rv.shift flags (w 12)) 1 = _
    rw [operand]
    exact dirtyMask _ _ (by omega)
  refine ⟨t,?_,index,?_⟩
  · unfold t flag
    iterate 3 refine Live.put ?_ _ _ (by decide)
    exact data
  apply hit.then_segment image (by decide)
  rw [code.clean,data.deques,show rv.plus pool 1874 = pool+1874 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load source.flags (show readLE m 2 (pool+1874) = flags from rfl) ?_
  change Link.Reaches _ (if t 11 = 0 then _ else _) _ _
  rw [bit]
  cases dirty m pool (tag.toNat-192) <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
