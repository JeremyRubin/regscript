import RegScript.ReleasePartitions
import RegScript.ScanEquation

namespace RegScript.ReleaseRange
open Wire

/-- The source header returns a raw marker even in a routine. Its caller
checks the final status of definition preflight separately. -/
def physical (dir : ReleaseControl.Directory) (definition : Bool) (loops : Nat) (h : UInt8)
    (tail : Bytes) : Option Frame :=
  (ReleaseControl.frame dir definition loops h tail).map (·.physical tail)

theorem partition (dir : ReleaseControl.Directory) (definition : Bool) (loops : Nat) (h : UInt8)
    (tail : Bytes) (f : Frame) (ok : physical dir definition loops h tail = some f) :
    f.partitions tail := by
  unfold physical at ok
  cases p : ReleaseControl.frame dir definition loops h tail with
  | none => simp [p] at ok
  | some fr =>
    simp [p] at ok
    subst f
    exact ReleaseControl.frame_parts _ _ _ _ _ _ p

def observed (definition : Bool) : PreflightResult → PreflightResult
  | .marker => if definition then .malformed else .marker
  | r => r

private theorem observe_continue (definition : Bool) (a b : PreflightResult) :
    observed definition (a.continueWith b) = (observed definition a).continueWith (observed definition b) := by
  cases definition <;> cases a <;> rfl

section
variable (dir : ReleaseControl.Directory) (definition : Bool)

def scanFuel : Nat → Nat → Nat → Bytes → PreflightResult
  | _, _, _, [] => .complete
  | 0, _, _, _::_ => .malformed
  | fuel+1, i, d, h::tail =>
    match physical dir definition d h tail with
    | none => .malformed
    | some .success => .marker
    | some (.op _ rest) => scanFuel fuel i d rest
    | some (.loop _ body rest) =>
      if d ≥ 4 then .malformed else
        (scanFuel fuel i (d+1) body).continueWith (scanFuel fuel i d rest)
    | some (.branch _ _ yes no rest) =>
      if i ≥ 32 then .malformed else
        (scanFuel fuel (i+1) d yes).continueWith
          ((scanFuel fuel (i+1) d no).continueWith (scanFuel fuel i d rest))

def status : ReleaseControl.Status → PreflightResult
  | .invalid => .malformed
  | .marker => .marker
  | .complete => .complete

theorem scanFuel_eq (fuel i d : Nat) (wire : Bytes) :
    observed definition (scanFuel dir definition fuel i d wire) =
      status (ReleaseControl.scanBytes dir definition fuel ⟨d,i⟩ wire) := by
  induction fuel generalizing i d wire with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons h bs =>
      simp only [scanFuel, ReleaseControl.scanBytes, physical]
      cases rd : ReleaseControl.frame dir definition d h bs with
      | none => rfl
      | some fr =>
        cases fr with
        | special a tail => exact ih _ _ _
        | ordinary fr =>
          cases fr with
          | success => cases definition <;> rfl
          | op args rest => exact ih _ _ _
          | loop last body rest =>
            simp only [Option.map_some, ReleaseControl.Frame.physical]
            change observed definition (if d ≥ 4 then _ else _) = status (if d ≥ 4 then _ else _)
            split <;> first | rfl | skip
            rw [observe_continue, ih, ih]
            cases ReleaseControl.scanBytes dir definition fuel ⟨d+1,i⟩ body <;> rfl
          | branch cond n yes no rest =>
            simp only [Option.map_some, ReleaseControl.Frame.physical]
            change observed definition (if i ≥ 32 then _ else _) = status (if i ≥ 32 then _ else _)
            split <;> first | rfl | skip
            rw [observe_continue, observe_continue, ih, ih, ih]
            cases ReleaseControl.scanBytes dir definition fuel ⟨d,i+1⟩ yes <;>
              cases ReleaseControl.scanBytes dir definition fuel ⟨d,i+1⟩ no <;> rfl

theorem fuel_irrelevant (a b i d : Nat) (wire : Bytes) (ha : wire.length ≤ a) (hb : wire.length ≤ b) :
    scanFuel dir definition a i d wire = scanFuel dir definition b i d wire := by
  induction a generalizing b i d wire with
  | zero =>
    have nil : wire = [] := List.length_eq_zero_iff.mp (by omega)
    subst wire
    cases b <;> rfl
  | succ a ih =>
    cases wire with
    | nil => cases b <;> rfl
    | cons h tail =>
      cases b with
      | zero => simp at hb
      | succ b =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at ha hb
        simp only [scanFuel]
        cases p : physical dir definition d h tail with
        | none => rfl
        | some f =>
          have part := partition _ _ _ _ _ _ p
          cases f with
          | success => rfl
          | op args rest =>
            change tail = args ++ rest at part
            rw [part, List.length_append] at ha hb
            exact ih _ _ _ _ (by omega) (by omega)
          | loop c body rest =>
            obtain ⟨pre, _, eq⟩ := part
            rw [eq] at ha hb
            simp only [List.length_append] at ha hb
            dsimp only
            rw [ih b i (d+1) body (by omega) (by omega), ih b i d rest (by omega) (by omega)]
          | branch c n yes no rest =>
            obtain ⟨pre, _, eq⟩ := part
            rw [eq] at ha hb
            simp only [List.length_append] at ha hb
            dsimp only
            rw [ih b (i+1) d yes (by omega) (by omega), ih b (i+1) d no (by omega) (by omega),
              ih b i d rest (by omega) (by omega)]

def scanPart (i d : Nat) (bs : Bytes) := scanFuel dir definition bs.length i d bs

theorem scanPart_nil (i d : Nat) : scanPart dir definition i d [] = .complete := rfl

theorem scanPart_cons (i d : Nat) (h : UInt8) (tail : Bytes) :
    scanPart dir definition i d (h::tail) =
      match physical dir definition d h tail with
      | none => .malformed
      | some .success => .marker
      | some (.op _ rest) => scanPart dir definition i d rest
      | some (.loop _ body rest) =>
        if d ≥ 4 then .malformed else
          (scanPart dir definition i (d+1) body).continueWith (scanPart dir definition i d rest)
      | some (.branch _ _ yes no rest) =>
        if i ≥ 32 then .malformed else
          (scanPart dir definition (i+1) d yes).continueWith
            ((scanPart dir definition (i+1) d no).continueWith (scanPart dir definition i d rest)) := by
  simp only [scanPart, List.length_cons, scanFuel]
  cases p : physical dir definition d h tail with
  | none => rfl
  | some f =>
    have part := partition _ _ _ _ _ _ p
    have enough (i d : Nat) (bs : Bytes) (le : bs.length ≤ tail.length) :
        scanFuel dir definition tail.length i d bs = scanFuel dir definition bs.length i d bs :=
      fuel_irrelevant _ _ _ _ _ _ _ le (Nat.le_refl _)
    cases f with
    | success => rfl
    | op args rest =>
      change tail = args ++ rest at part
      apply enough
      simp [part]
    | loop c body rest =>
      obtain ⟨pre, _, eq⟩ := part
      dsimp only
      rw [enough i (d+1) body (by simp [eq]; omega), enough i d rest (by simp [eq]; omega)]
    | branch c n yes no rest =>
      obtain ⟨pre, _, eq⟩ := part
      dsimp only
      rw [enough (i+1) d yes (by simp [eq]; omega), enough (i+1) d no (by simp [eq]; omega),
        enough i d rest (by simp [eq]; omega)]

end
end RegScript.ReleaseRange
