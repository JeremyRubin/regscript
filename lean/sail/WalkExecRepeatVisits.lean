import WalkExecControlCode

/-! Induct over the remaining visits, including the last. Each
  body runs under its own ordinal. Returning and rewinding do not
  affect the work charged or the number of dispatches. -/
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

theorem ChargedRun.prepend (run : ChargedRun text domain s v caller pc a site owner
    work calls cost ticks p) (same : ControlWrites v a m) (entry : DequeCaller domain v caller pc) :
    ChargedRun text domain s v caller pc m site owner work calls cost ticks p := by
  unfold ChargedRun at run ⊢
  split
  · rename_i enough
    rw [if_pos enough] at run
    obtain ⟨b, table, stream, done⟩ := run
    exact ⟨b, table.trans (same.table entry), fun h => stream (same.stream entry h), done⟩
  rename_i short
  rwa [if_neg short] at run

theorem AtRange.visits
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      (cur.repeatBody x) fs (repeatFrame cur x ids left :: frames) (ord.toNat::ids) m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth < cur.depth) (positive : x.width.toNat ≠ 0)
    (valid : (cur.repeatTail x).valid program)
    (body : ∀ {a work calls left} {ord : UInt8},
      AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.repeatBody x) fs (repeatFrame cur x ids left :: frames) (ord.toNat::ids) a work calls →
      ChargedRun text domain s v caller pc a site owner work calls cost ticks
        (AtRange text domain s v caller pc site start owner program count addr bytes
          (cur.bodyEnd x) fs (repeatFrame cur x ids left :: frames) (ord.toNat::ids))) :
    ChargedRun text domain s v caller pc m site owner work calls ((left+1)*cost) ((left+1)*ticks)
      (AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.repeatTail x) fs frames ids) := by
  induction left generalizing m work calls ord with
  | zero =>
    rw [Nat.one_mul, Nat.one_mul]
    apply (body before).bind (rest := 0) (more := 0)
    intro a u c after
    obtain ⟨b, same, loop, state, data⟩ := after.1.repeatLeave code.resume code.driver
      entry after.2 valid
    exact ChargedRun.control same entry ⟨loop.nested code.driver entry state deep, data⟩
  | succ left ih =>
    rw [Nat.succ_mul _ cost, Nat.succ_mul _ ticks, Nat.add_comm _ cost, Nat.add_comm _ ticks]
    apply (body before).bind
    intro a u c after
    obtain ⟨b, same, walk, data⟩ := after.1.repeatRewind code.resume code.driver
      entry after.2 positive
    exact (ih (ord := ord+1) ⟨walk, data⟩).prepend same entry

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
