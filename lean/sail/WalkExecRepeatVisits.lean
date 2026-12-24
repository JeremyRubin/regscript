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
    work calls cost ticks p) (same : ControlWrites v a m) :
    ChargedRun text domain s v caller pc m site owner work calls cost ticks p := by
  unfold ChargedRun at run ⊢
  split
  · rename_i enough
    rw [if_pos enough] at run
    obtain ⟨b, writes, done⟩ := run
    exact ⟨b, writes.trans same.range, done⟩
  rename_i short
  rw [if_neg short] at run
  exact run.prepend same.range

def visitTotal (f : Nat → Nat) (first count : Nat) :=
  ((List.range' first count).map f).sum

theorem visitTotal.succ (f : Nat → Nat) (first count : Nat) :
    visitTotal f first (count+1) = f first + visitTotal f (first+1) count := by
  rw [visitTotal, List.range'_succ, List.map_cons, List.sum_cons]
  rfl

theorem AtRange.visits {track : Prop} {fees dispatches : Nat → Nat}
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      (cur.repeatBody x) fs (repeatFrame cur x ids left :: frames) (ord.toNat::ids) m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth < cur.depth) (positive : x.width.toNat ≠ 0)
    (valid : (cur.repeatTail x).valid program)
    (bound : ord.toNat + left ≤ x.last.toNat)
    (body : ∀ {a work calls left} {ord : UInt8}, ord.toNat ≤ x.last.toNat → RangeWrites v a m →
      AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.repeatBody x) fs (repeatFrame cur x ids left :: frames) (ord.toNat::ids) a work calls →
      ChargedRun text domain s v caller pc a site owner work calls (fees ord.toNat) (dispatches ord.toNat)
        (WithInactive track v (ord.toNat::ids) (AtRange text domain s v caller pc site start owner program count addr bytes
          (cur.bodyEnd x) fs (repeatFrame cur x ids left :: frames) (ord.toNat::ids)))) :
    ChargedRun text domain s v caller pc m site owner work calls
      (visitTotal fees ord.toNat (left+1)) (visitTotal dispatches ord.toNat (left+1))
      (WithInactive track v ids (AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.repeatTail x) fs frames ids)) := by
  induction left generalizing m work calls ord with
  | zero =>
    simp only [visitTotal, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    apply (body (by omega) (.refl _ _) before).bind (rest := 0) (more := 0)
    rintro a u c _ ⟨after, _⟩
    obtain ⟨b, same, loop, state, data, leave⟩ := after.1.repeatLeave code.resume code.driver
      entry after.2 valid
    exact ChargedRun.control same ⟨⟨loop.nested code.driver entry state deep, data⟩,
      fun _ => leave (.cons _ _ _ _)⟩
  | succ left ih =>
    rw [visitTotal.succ, visitTotal.succ]
    apply (body (by omega) (.refl _ _) before).bind
    rintro a u c writes ⟨after, _⟩
    obtain ⟨b, same, walk, data⟩ := after.1.repeatRewind code.resume code.driver
      entry after.2 positive
    have next : (ord+1).toNat = ord.toNat+1 := by
      have := x.last.toNat_lt
      rw [UInt8.toNat_add, UInt8.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [← next]
    exact (ih (ord := ord+1) ⟨walk, data⟩ (by omega)
      (fun bound change => body bound (change.trans (same.range.trans writes)))).prepend same

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
