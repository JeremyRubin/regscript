import RegScript.RV.Segment

/-! Relocations propose the list. The linked instructions determine which
pairs exist and what executing them does, including ordinary tail jumps. -/
namespace RegScript.RV64.Replay

/-- Check the two actual instructions at an ordinary non-relaxed call
site. Derive both immediates from the image, including negative lows. -/
def callTarget (code : List Insn) (pc : Nat) : Option Nat :=
  match code[pc]?, code[pc+1]? with
  | some (.mk .auipc 1 0 hi), some (.mk .jalr 1 1 lo) =>
    some (jalrTarget (auipc (address pc) hi) lo)
  | _, _ => none

theorem direct_call {code : List Insn} {pc dest : Nat}
    (target : callTarget code pc = some (address dest)) (r : Registers) :
    runSegment code rv 2 pc r = .tail (address dest) (put r 1 (address (pc+2))) := by
  unfold callTarget at target
  split at target
  · rename_i hi lo first second
    have link := Option.some.inj target
    rw [runSegment, first]
    let upper := auipc (address pc) hi
    change runSegment code rv 1 (pc+1) (put r 1 upper) = _
    rw [runSegment, second]
    change dispatch code.length (jalrTarget upper lo)
      (put (put r 1 upper) 1 (address (pc+2))) (runSegment code rv 0) = _
    rw [link, dispatch_zero]
    congr 1
    funext i
    by_cases h : i = 1 <;> simp [put, h]
  contradiction

structure Transfer where
  pc : Nat
  dest : Nat
  tail : Bool
  hi : Nat
  lo : Nat
  deriving DecidableEq

def Transfer.pair (t : Transfer) : Nat × Insn × Option Insn :=
  if t.tail then
    (t.pc, .mk .auipc 6 0 t.hi, some (.mk .jalr 0 6 t.lo))
  else
    (t.pc, .mk .auipc 1 0 t.hi, some (.mk .jalr 1 1 t.lo))

def Transfer.upper (t : Transfer) := auipc (address t.pc) t.hi

def Transfer.valid (t : Transfer) : Bool :=
  jalrTarget t.upper t.lo == address t.dest

def Transfer.after (t : Transfer) (r : Registers) :=
  if t.tail then put r 6 t.upper else put r 1 (address (t.pc+2))

private def isAUIPC : Insn → Bool
  | .mk .auipc _ _ _ => true
  | _ => false

/-- Include every AUIPC, even one without a successor. An unknown use
of AUIPC cannot disappear from the comparison with the proposed list. -/
def pairs (pc : Nat) : List Insn → List (Nat × Insn × Option Insn)
  | [] => []
  | i :: xs =>
    let rest := pairs (pc+1) xs
    if isAUIPC i then
      (pc, i, xs.head?) :: rest
    else rest

private theorem locate {xs : List Insn} {pc site : Nat} {i j : Insn}
    (h : (site, i, some j) ∈ pairs pc xs) :
    ∃ k, pc+k = site ∧ xs[k]? = some i ∧ xs[k+1]? = some j := by
  induction xs generalizing pc with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    have next (later : (site, i, some j) ∈ pairs (pc+1) xs) := ih later
    rw [pairs] at h
    split at h
    · rcases List.mem_cons.mp h with same | later
      · obtain ⟨rfl, rfl, eq⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj same)
        exact ⟨0, rfl, rfl, by cases xs <;> exact eq.symm⟩
      obtain ⟨k, atK, a, b⟩ := next later
      exact ⟨k+1, by omega, a, b⟩
    obtain ⟨k, atK, a, b⟩ := next h
    exact ⟨k+1, by omega, a, b⟩

theorem transfer {code : List Insn} {ts : List Transfer} (exactPairs : pairs 0 code = ts.map Transfer.pair)
    (targets : ts.all Transfer.valid = true) {t : Transfer} (member : t ∈ ts) (r : Registers) :
    runSegment code rv 2 t.pc r = .tail (address t.dest) (t.after r) := by
  have link : jalrTarget t.upper t.lo = address t.dest :=
    beq_iff_eq.mp (show Transfer.valid t = true from List.all_eq_true.mp targets _ member)
  have found : t.pair ∈ pairs 0 code := exactPairs.symm ▸ List.mem_map_of_mem member
  unfold Transfer.pair at found
  split at found <;> rename_i tail
  all_goals
    obtain ⟨k, eq, first, second⟩ := locate found
    rw [Nat.zero_add] at eq
    subst k
  · rw [runSegment, first]
    change runSegment code rv 1 (t.pc+1) (put r 6 t.upper) = _
    rw [runSegment, second, Transfer.after, if_pos tail]
    change dispatch code.length (jalrTarget t.upper t.lo) (put r 6 t.upper) (runSegment code rv 0) = _
    rw [link, dispatch_zero]
  · rw [Transfer.after, if_neg tail]
    apply direct_call
    rw [callTarget, first, second]
    exact congrArg some link

end RegScript.RV64.Replay
