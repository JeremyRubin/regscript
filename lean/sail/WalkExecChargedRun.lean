import WalkExecRepeatRun

/-! Compose exact costs across subranges. Work is checked before
  subtraction and the two machine counters use 32-bit arithmetic.
  A failed prefix already supplies the enclosing cleanup trace. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site}
variable {j left pos width parent value : Nat} {b : RAM} {t : Cpu}
  {next : List Saved} {outer : List Nat}
variable {origin : Nat}
variable {cost ticks rest more depth : Nat} {policy take : Nat}
  {p q : RAM → Work → UInt32 → Prop}

def ChargedRun (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) (work : Work) (calls : UInt32)
    (cost ticks : Nat) (p : RAM → Work → UInt32 → Prop) :=
  if cost ≤ work.remaining.toNat then
    ∃ a, TableIntact v a m ∧ KeepsStream v a m ∧
      p a (bodyCost work cost) (calls+ticks.toUInt32)
  else ∃ a, ThroughFree text domain s v caller pc a site owner false

theorem bodyCost.add (work : Work) (cost rest : Nat) :
    bodyCost (bodyCost work cost) rest = bodyCost work (cost+rest) := by
  unfold bodyCost
  rw [show (cost+rest).toUInt32 = cost.toUInt32+rest.toUInt32 from UInt32.ofNat_add _ _,
    UInt32.add_assoc]
  congr 1
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.sub_sub]

theorem bodyCost.remaining (enough : cost ≤ work.remaining.toNat) :
    (bodyCost work cost).remaining.toNat = work.remaining.toNat-cost := by
  have cast : cost.toUInt32.toNat = cost := UInt32.toNat_ofNat_of_lt'
    (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt)
  have le : cost.toUInt32 ≤ work.remaining := by rw [UInt32.le_iff_toNat_le, cast]; exact enough
  simp only [bodyCost, UInt32.toNat_sub_of_le _ _ le, cast]

theorem ChargedRun.zero (start : p m work calls) :
    ChargedRun text domain s v caller pc m site owner work calls 0 0 p := by
  rw [ChargedRun, if_pos (Nat.zero_le _)]
  refine ⟨m, fun _ _ => rfl, fun h => h, ?_⟩
  simpa [bodyCost] using start

theorem ChargedRun.bind
    (first : ChargedRun text domain s v caller pc m site owner work calls cost ticks p)
    (later : ∀ {a u c}, p a u c →
      ChargedRun text domain s v caller pc a site owner u c rest more q) :
    ChargedRun text domain s v caller pc m site owner work calls (cost+rest) (ticks+more) q := by
  unfold ChargedRun at first ⊢
  split at first
  · rename_i enough
    obtain ⟨a, table, stream, done⟩ := first
    have result := later done
    have fits : rest ≤ (bodyCost work cost).remaining.toNat ↔ cost+rest ≤ work.remaining.toNat := by
      rw [bodyCost.remaining enough]; omega
    rw [ChargedRun, bodyCost.add, UInt32.add_assoc] at result
    rw [show (ticks+more).toUInt32 = ticks.toUInt32+more.toUInt32 from UInt32.ofNat_add _ _]
    split
    · rename_i funded
      rw [if_pos (fits.mpr funded)] at result
      obtain ⟨b, keep, same, final⟩ := result
      exact ⟨b, keep.trans table, fun h => same (stream h), final⟩
    rename_i fail
    rwa [if_neg (mt fits.mp fail)] at result
  rw [if_neg (by omega)]
  exact first

theorem ChargedRun.control (same : ControlWrites v a m) (entry : DequeCaller domain v caller pc)
    (start : p a work calls) : ChargedRun text domain s v caller pc m site owner work calls 0 0 p := by
  rw [ChargedRun, if_pos (Nat.zero_le _)]
  refine ⟨a, same.table entry, same.stream entry, ?_⟩
  simpa [bodyCost] using start

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
