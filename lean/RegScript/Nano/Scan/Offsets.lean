import RegScript.Nano.Program.Tokens

namespace RegScript.NanoBase.ScanOffsets
open ReleaseControl

mutual
  def instr (base : Nat) : Instr → Instr
    | .atom off op => .atom (off-base) op
    | .loop last size xs => .loop last size (code base xs)
    | .branch cond xs ys => .branch cond (code base xs) (code base ys)
  def code (base : Nat) : List Instr → List Instr
    | [] => []
    | x::xs => instr base x :: code base xs
end

def parsed (base : Nat) : Parsed → Parsed
  | .code xs => .code (code base xs)
  | .invalid => .invalid
  | .success => .success

private theorem list_eq (base : Nat) (xs : List Instr) : code base xs = xs.map (instr base) := by
  induction xs with | nil => rfl | cons x xs ih => simp [code,ih]

private def cont (v : Parsed) (f : List Instr → Parsed) : Parsed :=
  match v with | .code xs => f xs | other => other

private theorem cont_eq (base : Nat) (x y : Parsed) (a b : List Instr → Parsed)
    (first : parsed base x = y) (step : ∀ xs, parsed base (a xs) = b (code base xs)) :
    parsed base (cont x a) = cont y b := by
  rw [←first]
  cases x with | invalid | success => rfl | code xs => exact step xs

/-- A directory window uses absolute positions to address the backing
program. Opcode sites in a callee or main are numbered from its own
start, including instructions nested in either arm or a loop. -/
theorem scanRange_eq (d : Directory) (mode : Option Nat) (base fuel localPC : Nat) (depth : Depth) (wire : Bytes)
    (rev : List Instr) :
    parsed base (scanRange d mode fuel (base+localPC) depth wire rev Scanner.frame) =
      scanRange d mode fuel localPC depth wire (code base rev) Scanner.frame := by
  induction fuel generalizing localPC wire rev depth with
  | zero =>
    cases wire with | nil => simp [scanRange,parsed,list_eq] | cons h tail => rfl
  | succ fuel ih =>
    cases wire with
    | nil => simp [scanRange,parsed,list_eq]
    | cons h tail =>
      rw [scanRange,scanRange]
      cases found : Scanner.frame d mode depth.loops h tail with
      | none => rfl
      | some framed =>
        cases framed with
        | special op rest =>
          have shorter := (ProgramTokens.special_suffix _ _ _ _ _ _ _ found).length_le
          have move : base+localPC+1+tail.length-rest.length=base+(localPC+1+tail.length-rest.length) := by omega
          simpa only [move,code,instr,Nat.add_sub_cancel_left] using
            ih (localPC+1+tail.length-rest.length) depth rest (.atom (base+localPC) op::rev)
        | ordinary item =>
          cases item with
          | success => cases mode <;> rfl
          | op args rest =>
            simpa only [Nat.add_assoc,code,instr,Nat.add_sub_cancel_left] using
              ih (localPC+1+args.length) depth rest (.atom (base+localPC) (.ordinary h args)::rev)
          | loop last body rest =>
            by_cases deep : depth.loops ≥ RoutineDepth.repeatLimit
            · simp only [deep,if_true,parsed]
            · simp only [deep,if_false]
              let inner : Depth := {depth with loops := depth.loops+1}
              change parsed base (cont (scanRange d mode fuel _ inner body [] _) _) = cont (scanRange d mode fuel _ inner body [] _) _
              apply cont_eq
              · simpa only [Nat.add_assoc,code] using ih (localPC+3) inner body []
              · intro xs
                simpa only [Nat.add_assoc,code,instr] using
                  ih (localPC+3+body.length) depth rest (.loop last body.length xs::rev)
          | branch cond head yes no rest =>
            by_cases deep : depth.branches ≥ RoutineDepth.conditionalLimit
            · simp only [deep,if_true,parsed]
            · simp only [deep,if_false]
              let inner : Depth := {depth with branches := depth.branches+1}
              change parsed base (cont (scanRange d mode fuel _ inner yes [] _) _) = cont (scanRange d mode fuel _ inner yes [] _) _
              apply cont_eq
              · simpa only [Nat.add_assoc,code] using ih (localPC+head) inner yes []
              · intro ys
                change parsed base (cont (scanRange d mode fuel _ inner no [] _) _) = cont (scanRange d mode fuel _ inner no [] _) _
                apply cont_eq
                · simpa only [Nat.add_assoc,code] using ih (localPC+head+yes.length) inner no []
                · intro ns
                  simpa only [Nat.add_assoc,code,instr] using
                    ih (localPC+head+yes.length+no.length) depth rest (.branch cond ys ns::rev)

theorem window_eq (d : Directory) (mode : Option Nat) (wire : Bytes) (start len : Nat) (fits : start+len≤wire.length) :
    parsed start (scanRange d mode len start ⟨0,0⟩ ((wire.drop start).take len) [] Scanner.frame) =
      scan d mode ((wire.drop start).take len) Scanner.frame := by
  have width : ((wire.drop start).take len).length = len := by simp; omega
  simpa only [Nat.add_zero,code,scan,width] using scanRange_eq d mode start len 0 ⟨0,0⟩ ((wire.drop start).take len) []

end RegScript.NanoBase.ScanOffsets
