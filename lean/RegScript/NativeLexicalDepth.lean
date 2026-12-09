import RegScript.NativeWalkSimulation

namespace RegScript.Native
open Wire

/-- A single-target walk records the number of enclosing physical repeat
bodies. Header operands have their header's depth; half-open body ends
belong to the continuation. -/
def lexicalDepth (wire : Bytes) (target pc hi : Nat) : Nat :=
  if target ≤ pc ∨ hi ≤ target then 0 else
  let descend (lo stop : Nat) :=
    if pc < lo ∧ stop ≤ hi then lexicalDepth wire target lo stop else 0
  match rangeBytes wire pc hi with
  | [] => 0
  | h :: tail =>
    match frame h tail with
    | some (.op args _) => descend (pc + 1 + args.length) hi
    | some (.branch _ width yes no _) =>
      let start := pc + width
      let split := start + yes.length
      let stop := split + no.length
      if target < start then 0 else if target < split then descend start split
      else if target < stop then descend split stop else descend stop hi
    | some (.loop _ body _) =>
      let start := pc + 3
      let stop := start + body.length
      if target < start then 0 else if target < stop then 1 + descend start stop else descend stop hi
    | _ => 0
termination_by hi - pc
decreasing_by all_goals omega

/-- The depth query over the whole script agrees with the local query and
the number of enclosing repeats throughout this physical interval. -/
def AtDepth (wire : Bytes) (d pc hi : Nat) : Prop :=
  ∀ target, pc ≤ target → target < hi →
    lexicalDepth wire target 0 wire.length = d + lexicalDepth wire target pc hi

theorem AtDepth.root (wire : Bytes) : AtDepth wire 0 0 wire.length := by
  intro t _ _
  simp

theorem AtDepth.head {wire d pc hi} (depth : AtDepth wire d pc hi) (inside : pc < hi) :
    lexicalDepth wire pc 0 wire.length = d := by
  rw [depth pc (by omega) inside, lexicalDepth.eq_1]
  simp

private theorem covered {wire tail : Bytes} {pc hi : Nat} {h : UInt8}
    (bytes : rangeBytes wire pc hi = h :: tail) : pc + 1 + tail.length ≤ hi := by
  have len := congrArg List.length bytes
  simp [rangeBytes] at len
  omega

theorem AtDepth.op {wire d pc hi h tail args rest} (depth : AtDepth wire d pc hi)
    (bytes : rangeBytes wire pc hi = h :: tail) (parsed : frame h tail = some (.op args rest)) :
    AtDepth wire d (pc + 1 + args.length) hi := by
  intro target lo high
  rw [depth _ (by omega) high, lexicalDepth.eq_1]
  simp (disch := omega) only [if_neg (show ¬ (target ≤ pc ∨ hi ≤ target) by omega), bytes, parsed, if_pos]

theorem AtDepth.loop {wire d pc hi h tail n body rest} (depth : AtDepth wire d pc hi)
    (bytes : rangeBytes wire pc hi = h :: tail) (parsed : frame h tail = some (.loop n body rest)) :
    AtDepth wire (d + 1) (pc + 3) (pc + 3 + body.length) ∧
      AtDepth wire d (pc + 3 + body.length) hi := by
  obtain ⟨pre, width, part⟩ := frame_partitions _ _ _ parsed
  have length := congrArg List.length part
  simp only [List.length_append] at length
  have room := covered bytes
  have stop : pc + 3 + body.length ≤ hi := by omega
  constructor <;> intro t lo high <;>
    rw [depth t (by omega) (by omega), lexicalDepth.eq_1] <;>
    simp (disch := omega) only [if_pos, if_neg, bytes, parsed] <;> omega

theorem AtDepth.branch {wire d pc hi h tail sel width yes no rest} (depth : AtDepth wire d pc hi)
    (bytes : rangeBytes wire pc hi = h :: tail) (parsed : frame h tail = some (.branch sel width yes no rest)) :
    AtDepth wire d (pc + width) (pc + width + yes.length) ∧
      AtDepth wire d (pc + width + yes.length) (pc + width + yes.length + no.length) ∧
      AtDepth wire d (pc + width + yes.length + no.length) hi := by
  obtain ⟨pre, plen, part⟩ := frame_partitions _ _ _ parsed
  have length := congrArg List.length part
  simp only [List.length_append] at length
  have room := covered bytes
  have w : 0 < width := by omega
  have split : pc + width + yes.length ≤ hi := by omega
  have stop : pc + width + yes.length + no.length ≤ hi := by omega
  refine ⟨?_, ?_, ?_⟩ <;> intro t lo high <;>
    rw [depth t (by omega) (by omega), lexicalDepth.eq_1] <;>
    simp (disch := omega) only [if_pos, if_neg, bytes, parsed]

end RegScript.Native
