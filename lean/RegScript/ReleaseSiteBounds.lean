import RegScript.ReleaseSite
import RegScript.ReleasePartitions
import RegScript.NativeLayoutBounds

namespace RegScript.ReleaseSite
open ReleaseControl VM Native

private def scale (depth : Depth) := 256^(4-depth.loops)

private theorem atom_budget (size suffix used : Nat) (hd : Depth) (fits : suffix ≤ size) :
    (used+1) + suffix * scale hd ≤ used + (size+1)*scale hd := by
  have cap := Nat.mul_le_mul_right (scale hd) fits
  have positive : 0 < scale hd := Nat.pow_pos (by decide)
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- An arbitrary byte ordinal is permitted, including a value greater
than the requested number of visits. Both counters still fit. -/
theorem range_fits (d : Directory) (target : Nat) (fuel pc : Nat) (depth : Depth)
    (wire : Bytes) (ords : List UInt8) (acc out : SiteLayout) (used : Nat)
    (base : Fits acc used) (read : range d target (ords.map UInt8.toNat) fuel pc depth wire acc = some out) :
    Fits out (used + wire.length*256^(4-depth.loops)) := by
  induction fuel generalizing pc depth wire ords acc out used with
  | zero => cases wire <;> cases read; simpa using base
  | succ fuel ih =>
    cases wire with
    | nil => cases read; simpa using base
    | cons h tail =>
      simp only [range] at read
      cases fr : frame d false depth.loops h tail with
      | none => rw [fr] at read; cases read
      | some f =>
        rw [fr] at read
        simp only [bind,Option.bind_some] at read
        have parts := frame_parts _ _ _ _ _ _ fr
        have atom (rest : Bytes) (small : rest.length ≤ tail.length)
            (next : Nat) (ok : range d target (ords.map UInt8.toNat) fuel next depth rest
              (acc.append ⟨1,if pc = target then some 0 else none⟩) = some out) :
            Fits out (used + (h::tail).length * scale depth) :=
          (ih _ _ _ _ _ _ _ (base.append (unit_fits (pc=target))) ok).weaken
            (atom_budget tail.length rest.length used depth small)
        cases f with
        | special a rest =>
          have len := congrArg List.length parts
          simp at len
          exact atom rest (by omega) _ read
        | ordinary f =>
          cases f with
          | success => cases read
          | op args rest =>
            have len := congrArg List.length parts
            simp at len
            exact atom rest (by omega) _ read
          | branch cond n yes no rest =>
            obtain ⟨pre,preLen,eq⟩ := parts
            have geom := congrArg List.length eq
            simp only [List.length_append] at geom
            dsimp only at read
            by_cases room : depth.branches < RoutineDepth.conditionalLimit
            case neg => simp [guard,room,failure] at read
            let inner := {depth with branches := depth.branches+1}
            simp only [guard, room, if_true,pure,Option.bind_some] at read
            cases left : range d target (ords.map UInt8.toNat) fuel (pc+n) inner yes (acc.append ⟨1,none⟩) with
            | none => rw [show {depth with branches := depth.branches+1} = inner from rfl,left] at read; cases read
            | some x =>
              rw [show {depth with branches := depth.branches+1} = inner from rfl,left] at read
              simp only [Option.bind_some] at read
              cases right : range d target (ords.map UInt8.toNat) fuel (pc+n+yes.length) inner no x with
              | none => rw [right] at read; cases read
              | some y =>
                rw [right] at read
                simp only [Option.bind_some] at read
                have l := ih _ _ _ _ _ _ _ (base.append (show Fits ⟨1,none⟩ 1 by simp [Fits])) left
                have r := ih _ _ _ _ _ _ _ l right
                apply (ih _ _ _ _ _ _ _ r read).weaken
                change used+1+yes.length*scale depth+no.length*scale depth+rest.length*scale depth ≤
                  used+(tail.length+1)*scale depth
                have room := Nat.mul_le_mul_right (scale depth)
                  (show yes.length+no.length+rest.length ≤ tail.length by omega)
                simp only [Nat.add_mul] at room
                have positive : 0 < scale depth := Nat.pow_pos (by decide)
                rw [Nat.add_mul,Nat.one_mul]; omega
          | loop count body rest =>
            dsimp only at read
            obtain ⟨pre,preLen,eq⟩ := parts
            have geom := congrArg List.length eq
            simp only [List.length_append] at geom
            by_cases room : depth.loops < 4
            · simp only [RoutineDepth.repeatLimit, guard, room, if_true, pure, Option.bind_some] at read
              let inner := {depth with loops := depth.loops+1}
              cases sub : range d target (ords.map UInt8.toNat).tail fuel (pc+3) inner body ⟨0,none⟩ with
              | none => rw [show {depth with loops := depth.loops+1} = inner from rfl,sub] at read; cases read
              | some x =>
                rw [show {depth with loops := depth.loops+1} = inner from rfl,sub] at read
                simp only [Option.bind_some] at read
                rw [← List.map_tail] at sub
                have xfit := ih _ _ _ _ _ _ 0 (by simp [Fits]) sub
                simp only [Nat.zero_add] at xfit
                have repeated := repeat_fits count ords x _ xfit
                apply (ih _ _ _ _ _ _ _ (base.append repeated) read).weaken
                have power : scale depth = scale inner * 256 := by
                  simp only [scale, inner]
                  rw [show 4-depth.loops = (4-(depth.loops+1))+1 by omega,Nat.pow_succ]
                change used + 256*(body.length*scale inner)+rest.length*scale depth ≤
                  used + (tail.length+1)*scale depth
                have len := Nat.mul_le_mul_right (scale depth)
                  (show body.length+rest.length ≤ tail.length by omega)
                rw [Nat.add_mul] at len
                rw [Nat.mul_comm 256,Nat.mul_assoc,←power,Nat.add_mul,Nat.one_mul]; omega
            · simp [guard,RoutineDepth.repeatLimit,room,failure] at read

theorem uint64_exact (d : Directory) (target : Nat) (ords : List UInt8) (out : SiteLayout)
    (size : d.main.length ≤ 4000000)
    (ok : range d target (ords.map UInt8.toNat) d.main.length 0 ⟨0,0⟩ d.main ⟨0,none⟩ = some out) :
    out.width < 2^64 ∧ ∀ i, out.index = some i → i < 2^64 := by
  have bounds := range_fits d target _ _ _ _ ords _ out 0 (by simp [Fits]) ok
  have cap := Nat.mul_le_mul_right (256^4) size
  have fits : 4000000 * 256^4 < 2^64 := by decide
  exact ⟨by have := bounds.1; dsimp at this; omega,
    fun i hi => by have := bounds.2 i hi; dsimp at this; omega⟩

end RegScript.ReleaseSite
