import RegScript.Zstd.Header.Run

namespace RegScript.Zstd.Header
open RestrictedC (readField runInput cursorTree zstdTake)
open CSource.Clang (readDeclaration readDeclaration_sound)

/-- On truncation the local header retains all unread bits, including
any preceding successful refill. The caller receives no output word. -/
def exhausted (input : ByteArray) (h : Header) : Header :=
  let n := input.size - h.next
  ⟨input.size,h.bits + 2^h.available * little input h.next n,h.available + 8*n⟩

def report (failed : Header) : Option (Nat × Header) → Bool × Option Nat × Header
  | none => (false,none,failed)
  | some (value,h) => (true,some value,h)

private theorem exhausted_step (input : ByteArray) (h : Header) (present : h.next < input.size)
    (bits : h.bits < 2^h.available) :
    exhausted input ⟨h.next+1,h.bits ||| (byteAt input h.next <<< h.available),h.available+8⟩ =
      exhausted input h := by
  dsimp only [exhausted]
  rw [show input.size - h.next = input.size - (h.next + 1) + 1 by omega,little,
    Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt bits,Nat.shiftLeft_eq,Nat.add_comm (_ * _) h.bits,
    Nat.mul_comm (byteAt ..),Nat.pow_add,Nat.mul_add _ (byteAt ..),← Nat.mul_assoc,
    ← Nat.add_assoc]
  congr 1
  omega

/-- The fuel counts loop tests. Even an empty buffer needs at most
three tests for a field of at most ten bits. -/
theorem run_eq (input : ByteArray) (width : Nat) (h : Header) (fuel : Nat)
    (bounded : width ≤ 10) (backed : h.next ≤ input.size) (bits : h.bits < 2^h.available)
    (positive : 0 < fuel) (room : width + 8 ≤ h.available + 8*fuel) :
    run input width Native.inputOps h fuel imported.program =
      some (report (exhausted input h) (takeField input width h fuel)) := by
  induction fuel generalizing h with
  | zero => omega
  | succ fuel ih =>
    rw [takeField]
    by_cases more : readField.needsByte h.available width
    · rw [if_pos more,refill input width h fuel bounded more bits]
      change h.available < width at more
      change _ = some (report (exhausted input h) ((do
        let (p,pos,_) ← runInput 1 Native.inputOps h.next (input.size - h.next) none
        return Header.mk pos (h.bits ||| (byteAt input p <<< h.available)) (h.available + 8)).bind
          fun t => takeField input width t fuel))
      simp only [Native.take_cursor]
      by_cases empty : 1 > input.size - h.next
      · have done : exhausted input h = h := by
          simp [exhausted,show input.size = h.next by omega,little]
        rw [if_pos empty,done]
        rfl
      · rw [if_neg empty]
        have present : h.next < input.size := by omega
        have read : runInput 1 Native.inputOps h.next (input.size - h.next) none =
            some (h.next,h.next+1,input.size-h.next-1) := by
          rw [Native.take_cursor,if_neg empty]
        have ⟨_,_,_,_,_,bound⟩ := refill_bounds (h := h) (input := input) bounded more bits read
        let t : Header :=
          ⟨h.next+1,h.bits ||| (byteAt input h.next <<< h.available),h.available+8⟩
        change run input width Native.inputOps t fuel imported.program =
          some (report (exhausted input h) (takeField input width t fuel))
        rw [ih t present bound (by omega) (by dsimp [t]; omega),exhausted_step input h present bits]
    · rw [if_neg more,ready input width Native.inputOps h fuel bounded more]
      rfl

private def cursor :=
  (Recovery.imports.find? (fun x => x.program.name == "take")).get (by rfl)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Lower the parsed take body to the cursor operations used by the
interpreter. Both declarations come from the same decoder. -/
def invoke (input : ByteArray) (width : Nat) (h : Header) : Reply := do
  let (false,take) ← readDeclaration (cursorTree zstdTake) | none
  let ops ← CSource.Cursor.read .input (take.tree false)
  let (false,p) ← readDeclaration readField.tree | none
  run input width ops h 3 p

theorem parsed (input : ByteArray) (width : Nat) (h : Header) :
    invoke input width h = run input width Native.inputOps h 3 imported.program := by
  have takeMem : cursor ∈ Recovery.imports := List.get_find?_mem _
  have fieldMem : imported ∈ Recovery.imports := List.get_find?_mem _
  have take : readDeclaration (cursorTree zstdTake) = some (false,cursor.program) :=
    Recovery.read_imports _ (List.mem_append_left _ takeMem)
  have ops : CSource.Cursor.read .input (cursor.program.tree false) = some Native.inputOps := by
    rw [CSource.Cursor.read_iff,Native.input_ops]
    exact (readDeclaration_sound take).symm
  have field : readDeclaration readField.tree = some (false,imported.program) :=
    Recovery.read_imports _ (List.mem_append_left _ fieldMem)
  rw [invoke,take,field]
  change (CSource.Cursor.read .input (cursor.program.tree false)).bind
    (fun xs => run input width xs h 3 imported.program) = _
  rw [ops]
  rfl

private theorem exhausted_at (input : ByteArray) (pos : Nat) (valid : pos ≤ input.size * 8) :
    exhausted input (headerAt input pos) = buffered input pos input.size := by
  let next := (pos + 7) / 8
  change exhausted input (buffered input pos next) = _
  dsimp only [exhausted,buffered]
  have total : 8 * input.size - pos = (8*next - pos) + 8*(input.size - next) := by
    dsimp [next]
    omega
  have loaded : pos + (8*next - pos) = 8*next := by
    dsimp [next]
    omega
  rw [little_eq,total,bitRead_add,loaded]

/-- Every call writes exactly the requested field and preserves the
unread high bits, or returns false after buffering all available bytes. -/
theorem read_field (input : ByteArray) (pos width : Nat) (valid : pos ≤ input.size * 8)
    (bounded : width ≤ 10) :
    invoke input width (headerAt input pos) =
      some (if pos + width ≤ input.size * 8 then
        (true,some (bitRead input pos width),headerAt input (pos + width))
      else (false,none,buffered input pos input.size)) := by
  have backed : (headerAt input pos).next ≤ input.size := by
    dsimp [headerAt,buffered]
    omega
  rw [parsed,run_eq input width _ 3 bounded backed (bitRead_bound ..) (by decide) (by omega),
    header_eq input pos width valid bounded,exhausted_at input pos valid]
  split <;> rfl

/-- The FSE caller resumes at the bit position represented by the two
updated cursor fields. Only a true return permits reading the word. -/
def field (input : ByteArray) (pos width : Nat) : Option (Nat × Nat) := do
  guard (pos ≤ input.size * 8)
  let (true,some value,h) ← invoke input width (headerAt input pos) | none
  return (value,8*h.next - h.available)

theorem field_eq (input : ByteArray) (pos width : Nat) (bounded : width ≤ 10) :
    field input pos width = (do
      let value ← forward wordRead input pos width
      return (value,pos + width)) := by
  rw [wordRead_eq,field,forward]
  by_cases valid : pos ≤ input.size * 8
  · rw [read_field input pos width valid bounded]
    by_cases enough : pos + width ≤ input.size * 8
    · simp [guard,valid,enough,headerAt,buffered]
      omega
    · simp [guard,valid,enough]
      rfl
  · have short : ¬ pos + width ≤ input.size * 8 := by omega
    simp [guard,valid,short]
    rfl

open Lean in
run_cmd do
  for name in [``parsed,``run_eq,``read_field,``field_eq] do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in header proof {name}"

end RegScript.Zstd.Header
