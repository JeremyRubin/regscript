import WalkExecControlBytes
import WalkExecFlowCompose

/-! Recognize ranges with resident MOVE, VERIFY and control flow.
  Inspect both arms and each loop body once. The classifier never
  needs a register file, ordinal or dynamic execution trace. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId ReleaseBatch

def flowBytes (width : Nat) : Nat → Nat → Nat → List UInt8 → Bool
  | _, _, _, [] => true
  | 0, _, _, _::_ => false
  | _+1, _, _, [_] => false
  | fuel+1, loops, depth, op::arg::rest =>
    if op = 0x50 then
      match readLoop (arg::rest) with
      | none => false
      | some x => decide (loops < 4) &&
          flowBytes width fuel (loops+1) depth (x.rest.take x.width.toNat) &&
          flowBytes width fuel loops depth (x.rest.drop x.width.toNat)
    else if op = 0x53 then
      match branchPrefix rest with
      | none => false
      | some x => decide (depth < 32) &&
          flowBytes width fuel loops (depth+1) (x.arm true) &&
          flowBytes width fuel loops (depth+1) (x.arm false) &&
          flowBytes width fuel loops depth x.tail
    else if op = 0x52 then
      flowBytes width fuel loops depth rest
    else
      match rest with
      | [] => false
      | sel::tail =>
        decide (op.toNat / 16 = 11 ∧ op.toNat % 16 < 15 ∧ arg = 0x15 ∧
          localSelector width sel) &&
          flowBytes width fuel loops depth tail

theorem flowBytes.marker (width fuel loops depth : Nat) (op : UInt8)
    (marker : op = 0x5a ∨ op = 0x5b) (rest : Bytes) :
    flowBytes width fuel loops depth (op::rest) = false := by
  rcases marker with rfl | rfl <;> cases fuel <;> rcases rest with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> rfl

variable {width depth : Nat} {banks : List ReleaseMachine.Bank} {ids : List Nat}
  {file : Register → Bytes} {bs : Bytes}

theorem flowBytes.total {fuel : Nat} (ok : flowBytes width fuel ids.length depth bs = true) :
    FlowTotal width banks ids depth bs := by
  induction fuel generalizing ids depth bs with
  | zero =>
    cases bs with
    | nil => exact .nil
    | cons => contradiction
  | succ fuel ih =>
    match bs with
    | [] => exact .nil
    | [_] => contradiction
    | op::arg::rest =>
      simp only [flowBytes] at ok
      split at ok
      · subst op
        cases parsed : readLoop (arg::rest) with
        | none => rw [parsed] at ok; contradiction
        | some x =>
          simp only [parsed, Bool.and_eq_true, decide_eq_true_eq] at ok
          obtain ⟨⟨room, body⟩, tail⟩ := ok
          exact .loop room parsed (fun _ => ih body) (ih tail)
      split at ok
      · subst op
        cases parsed : branchPrefix rest with
        | none => rw [parsed] at ok; contradiction
        | some x =>
          simp only [parsed, Bool.and_eq_true, decide_eq_true_eq] at ok
          obtain ⟨⟨⟨room, left⟩, right⟩, tail⟩ := ok
          exact .branch room (branchPrefix.read parsed)
            (fun yes => by cases yes; exact ih right; exact ih left) (ih tail)
      split at ok
      · subst op
        exact .verify (ih ok)
      cases rest with
      | nil => contradiction
      | cons sel tail =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨family, dst, rfl, src⟩, checked⟩ := ok
        exact .copy family dst src (ih checked)

theorem flowBytes.sound {fuel : Nat} (ok : flowBytes width fuel ids.length depth bs = true)
    (bounded : ∀ r, (file r).length ≤ 520) :
    ∃ out, Flow width banks ids depth file bs out := by
  obtain ⟨out, run, _⟩ := flowBytes.total (banks := banks) ok file bounded
  exact ⟨out, run⟩

-- Each visit selects a MOVE using the ordinal, then VERIFY reads the result.
example :
    let bs : List UInt8 := [0xb0,0x15,0x11, 0x50,255,10,
      0x53,0x30,3,3, 0xb1,0x15,0, 0xb1,0x15,0x11, 0x52,1]
    flowBytes 1 bs.length 0 0 bs = true := by decide +kernel

-- A MOVE can follow a VERIFY but still needs its selector.
example : flowBytes 1 2 0 0 [0x52,0x11,0xb1,0x15,0] = true ∧
    flowBytes 1 2 0 0 [0x52,0x11,0xb1,0x15] = false := by decide +kernel

-- Even an unselected arm must fit its zero source into the workspace.
example :
    let bs : List UInt8 := [0x53,0x11,3,3,0xb0,0x15,0x11,0xb1,0x15,0x21]
    flowBytes 256 bs.length 0 0 bs = true ∧ flowBytes 255 bs.length 0 0 bs = false := by
  decide +kernel

-- Four nested maximum-count loops require only five levels of fuel.
example : flowBytes 1 5 0 0
    [0x50,255,12,0x50,255,9,0x50,255,6,0x50,255,3,0xb0,0x15,0x11] = true := by
  decide +kernel

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
