import RegScript.Nano.Symbolic.Write
import RegScript.Nano.Values.ReductionStep
import RegScript.ReleaseReductionOutput

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide ShaMessage

def fixed (width : Nat) (x : BVExpr w) : Checked :=
  ⟨.literal (.bin (.extract (8*width) w x) .eq (.const 0)),encode width x⟩

theorem fixed_eq (width : Nat) (x : BVExpr w) (env : BVExpr.Assignment)
    (lo : 1 ≤ width) (hi : width ≤ 8) :
    (fixed width x).eval env = CSource.ReleaseFieldOps.fixed (x.eval env).toNat width := by
  have test : ((x.eval env).extractLsb' (8*width) w == 0#w) = true ↔
      (x.eval env).toNat < 256^width := by
    rw [beq_iff_eq,← BitVec.toNat_inj,BitVec.extractLsb'_toNat,BitVec.toNat_zero,
      Nat.shiftRight_eq_div_pow,Nat.pow_mul]
    have bound := Nat.lt_of_le_of_lt (Nat.div_le_self (x.eval env).toNat (256^width))
      (x.eval env).isLt
    change (x.eval env).toNat / 256^width % 2^w = 0 ↔ _
    rw [Nat.mod_eq_of_lt bound,Nat.div_eq_zero_iff]
    simp
  change (if ((x.eval env).extractLsb' (8*width) w == 0#w) then
    some ((encode width x).map (byte env)) else none) = _
  simp only [test,encode_eq,CSource.ReleaseFieldOps.fixed,lo,hi,true_and]

namespace Reduction
open ReleaseReduction

def fold (mode : Mode) (pairs : List (ByteExpr × ByteExpr)) (acc : BVExpr 32) :=
  pairs.foldl (fun s p => ReductionStep.update mode s p.1 p.2) acc

theorem fold_eq (mode : Mode) (pairs : List (ByteExpr × ByteExpr)) (acc : BVExpr 32)
    (env : BVExpr.Assignment) (i : Nat) (room : i + pairs.length ≤ 520)
    (bound : (acc.eval env).toNat ≤ limit i mode) :
    ((fold mode pairs acc).eval env).toNat =
      (pairs.map (Prod.map (byte env) (byte env))).foldl (step mode) (acc.eval env).toNat := by
  induction pairs generalizing i acc with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨x,y⟩ := pair
    have next : step mode (acc.eval env).toNat (byte env x,byte env y) ≤ limit (i+1) mode :=
      fold_bound mode [(byte env x,byte env y)] i _ bound
    simp only [List.length_cons] at room
    have fit : limit (i+1) mode < 2^32 := by cases mode <;> simp only [limit] <;> omega
    have eq := ReductionStep.update_eq mode acc x y env (byte env x) (byte env y)
      rfl rfl (Nat.lt_of_le_of_lt next fit)
    have tail := ih (ReductionStep.update mode acc x y) (i+1) (by omega) (eq.symm ▸ next)
    rw [eq] at tail
    exact tail

private def little (x : Checked) : Checked := {x with data := x.data.reverse}

private theorem little_eq (x : Checked) (env : BVExpr.Assignment) :
    (little x).eval env = (x.eval env).map List.reverse := by
  simp only [Checked.eval,little,List.map_reverse]
  split <;> rfl

def compile (rhs flags : UInt8) (left right : Value) : Option Checked := do
  let mode ← ReleaseReduction.decode (flags.toNat / 8 % 16)
  let other := if flags.toNat < 128 then List.replicate left.length (literal rhs) else right
  guard (left.length ≤ 520 ∧ other.length = left.length)
  return little (fixed (flags.toNat % 8 + 1) (fold mode (left.zip other) (.const 0)))

theorem compile_eq (rhs flags : UInt8) (left right : Value) (env : BVExpr.Assignment) :
    (compile rhs flags left right).bind (Checked.eval env) =
      output rhs flags (left.map (byte env)) (right.map (byte env)) := by
  let other := if flags.toNat < 128 then List.replicate left.length (literal rhs) else right
  have mapped : (if flags.toNat < 128 then List.replicate left.length rhs else
      right.map (byte env)) = other.map (byte env) := by
    unfold other
    split
    · rw [List.map_replicate]; rfl
    · rfl
  unfold compile output
  cases ReleaseReduction.decode (flags.toNat / 8 % 16) with
  | none => rfl
  | some mode =>
    simp only [bind,Option.bind_some,List.length_map,mapped,reduce,guard]
    have shape : (if flags.toNat < 128 then List.replicate left.length (literal rhs)
        else right) = other := rfl
    simp only [shape]
    by_cases ok : left.length ≤ 520 ∧ other.length = left.length
    · simp only [if_pos ok,pure,Option.bind_some,List.zip_map]
      rw [little_eq, fixed_eq _ _ _ (by omega) (by omega),
        fold_eq mode (left.zip other) (.const 0) env 0
          (by rw [List.length_zip]; omega) (Nat.zero_le _)]
      rfl
    · simp only [if_neg ok]; rfl

theorem rows_eq (rhs flags : UInt8) (left right expected : Value)
    (i : Nat) (rows : Array WordSchedule.Row)
    (compiled : WordSchedule.compile (verify (compile rhs flags left right) expected) =
      .ok (i,rows)) (env : BVExpr.Assignment) :
    (WordSchedule.reconstruct i rows).map (BVLogicalExpr.eval env) = some true ↔
      output rhs flags (readValue env left) (readValue env right) =
        some (readValue env expected) := by
  rw [verify_rows _ _ _ _ compiled,compile_eq]
  rfl

/-- An immediate is data even if the same byte would be an invalid
source selector. The selected mode is public. -/
def execute (os : List Nat) (dst : Nat) (lhs rhs flags : UInt8) (s : State) : Paths State :=
  let result := do
    let left ← source os lhs s
    let right ← if flags.toNat < 128 then some [] else source os rhs s
    compile rhs flags left right
  writeChecked dst result s

theorem execute_eq {args : List UInt8} (os : List Nat) (dst : Nat) (lhs rhs flags : UInt8)
    {s : State} {t : ReleaseMachine.State} {ctx : VM.Context} {env : BVExpr.Assignment}
    (h : RepresentsCode env ctx args s t) :
    Option.Rel (RepresentsCode env ctx args) ((execute os dst lhs rhs flags s).eval env)
      ((ReleaseMachine.source os.head? lhs t).bind fun a =>
        (if flags.toNat < 128 then some ([],a.2) else
          ReleaseMachine.source os.head? rhs a.2).bind fun b =>
            (output rhs flags a.1 b.1).bind fun v =>
              (ReleaseMachine.write dst v b.2).map Prod.snd) := by
  unfold execute
  rw [source_eq os lhs h]
  cases source os lhs s with
  | none => exact .none
  | some left =>
    simp only [Option.map_some,Option.bind_some,bind]
    split
    · have result := writeChecked_eq dst (compile rhs flags left []) h
      rw [compile_eq] at result
      exact result
    · rw [source_eq os rhs h]
      cases source os rhs s with
      | none => exact .none
      | some right =>
        have result := writeChecked_eq dst (compile rhs flags left right) h
        rw [compile_eq] at result
        exact result

end Reduction
end RegScript.NanoBase.Symbolic
