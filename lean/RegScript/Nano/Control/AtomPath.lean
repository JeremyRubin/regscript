import RegScript.Nano.Scan.Offsets
import RegScript.ReleaseSiteFocus

namespace RegScript.NanoBase.AtomPath
open ReleaseControl ProgramTokens

/-- The exact leaf and its enclosing loop ordinals, outermost first. -/
inductive At (pc : Nat) (a : Atom) : List Nat → List Instr → Prop where
  | here (rest) : At pc a [] (.atom pc a::rest)
  | tail (i) {os rest} : At pc a os rest → At pc a os (i::rest)
  | left {os yes} (sel no rest) : At pc a os yes → At pc a os (.branch sel yes no::rest)
  | right {os no} (sel yes rest) : At pc a os no → At pc a os (.branch sel yes no::rest)
  | loop {os xs} (last size tail ord) : At pc a os xs → At pc a (ord::os) (.loop last size xs::tail)

theorem At.focus (h : At pc a os code) : ReleaseSite.Focus pc os code := by
  induction h with
  | here _ => exact .here ..
  | tail _ _ ih => exact .tail _ ih
  | left _ _ _ _ ih => exact .left _ _ _ ih
  | right _ _ _ _ ih => exact .right _ _ _ ih
  | loop _ _ _ _ _ ih => exact .loop _ _ _ _ ih

theorem At.localize (base : Nat) (h : At pc a os xs) : At (pc-base) a os (ScanOffsets.code base xs) := by
  induction h with
  | here _ => exact .here _
  | tail _ _ ih => exact .tail _ ih
  | left _ _ _ _ ih => exact .left _ _ _ ih
  | right _ _ _ _ ih => exact .right _ _ _ ih
  | loop _ _ _ _ _ ih => exact .loop _ _ _ _ ih

abbrev Permit := List Nat → Nat → Atom → Prop

/-- Active caller ordinals follow the local lexical ordinals of a
routine. Main begins with an empty caller stack. -/
def Covers (q : Permit) (os : List Nat) (xs : List Instr) : Prop :=
  ∀ (inner : List Nat) pc a, At pc a inner.reverse xs → q (inner++os) pc a

theorem Covers.tail (h : Covers q os (i::xs)) : Covers q os xs :=
  fun _ _ _ found => h _ _ _ (.tail i found)

theorem Covers.here (h : Covers q os (.atom pc a::xs)) : q os pc a := h [] pc a (.here _)

theorem Covers.left (h : Covers q os (.branch c yes no::xs)) : Covers q os yes :=
  fun _ _ _ found => h _ _ _ (.left c no xs found)

theorem Covers.right (h : Covers q os (.branch c yes no::xs)) : Covers q os no :=
  fun _ _ _ found => h _ _ _ (.right c yes xs found)

theorem Covers.loop (h : Covers q os (.loop last w body::xs)) (ord : Nat) : Covers q (ord::os) body := by
  intro inner pc a leaf
  have extended : At pc a (inner++[ord]).reverse (.loop last w body::xs) := by
    simpa using (At.loop last w xs ord leaf)
  simpa using h (inner++[ord]) pc a extended

def Located (d : Directory) (definition : Bool) (origin : Nat) : Permit := fun os pc a =>
  if definition then ∃ wire∈d.routines,∃ r,routine d wire=some r ∧
    ∃ inner outer,os=inner++outer ∧ At (pc-origin) a inner.reverse r.code
  else ∃ code,ReleaseControl.scan d false d.main=.code code ∧ At (pc-origin) a os.reverse code

private def prepend (rev : List Instr) : Parsed → Parsed
  | .code xs => .code (rev.reverse++xs)
  | .invalid => .invalid
  | .success => .success

private theorem accum (rd : Reader) (mode : Bool) (fuel pc len : Nat) (d : Depth) (a b : List Instr) :
    range rd mode fuel pc len d (a++b)=prepend b (range rd mode fuel pc len d a) := by
  induction fuel generalizing pc len d a b with
  | zero => cases len <;> simp [range,prepend]
  | succ fuel ih =>
    cases len with
    | zero => simp [range,prepend]
    | succ len =>
      simp only [range]
      cases rd pc (len+1) d.loops with
      | invalid => rfl
      | marker => cases mode <;> rfl
      | atom w op => exact ih _ _ _ (.atom pc op::a) b
      | loop last w =>
        by_cases room : d.loops≥RoutineDepth.repeatLimit
        · simp [room,prepend]
        · simp only [if_neg room]
          cases range rd mode fuel (pc+3) w {d with loops := d.loops+1} [] with
          | success | invalid => rfl
          | code body => exact ih _ _ _ (.loop last w body::a) b
      | branch c h y no =>
        by_cases room : d.branches≥RoutineDepth.conditionalLimit
        · simp [room,prepend]
        · simp only [if_neg room]
          cases range rd mode fuel (pc+h) y {d with branches := d.branches+1} [] with
          | success | invalid => rfl
          | code yes =>
            cases range rd mode fuel (pc+h+y) no {d with branches := d.branches+1} [] with
            | success | invalid => rfl
            | code neither => exact ih _ _ _ (.branch c yes neither::a) b

theorem tailCode (rd : Reader) (mode : Bool) (fuel pc len : Nat) (d : Depth) (i : Instr) (xs : List Instr)
    (hit : range rd mode fuel pc len d [i]=.code xs) :
    ∃ tail,range rd mode fuel pc len d []=.code tail ∧ xs=i::tail := by
  have joined := accum rd mode fuel pc len d [] [i]
  simp only [List.nil_append,hit] at joined
  cases parsed : range rd mode fuel pc len d [] with
  | invalid | success => rw [parsed] at joined;contradiction
  | code ys => rw [parsed] at joined;exact ⟨ys,rfl,Parsed.code.inj joined⟩

end RegScript.NanoBase.AtomPath
