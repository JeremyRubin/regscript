import ExecShaWord

/-! The machine expands the whole schedule before starting compression.
  The reference round appends one word on demand. A completed schedule
  preserves every prefix read by an earlier round. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open Extensions.StreamingSha

abbrev ops := Hash.blockWords Hash.nativeWords
abbrev read (w : Array UInt32) (i : Nat) := w[i]?.getD 0

def nextWord (a b x y : UInt32) :=
  let lo := ops.xor (ops.xor (ops.rotate x 7) (ops.rotate x 18)) (ops.shift x 3)
  let hi := ops.xor (ops.xor (ops.rotate y 17) (ops.rotate y 19)) (ops.shift y 10)
  ops.add (ops.add hi b) (ops.add lo a)

def expand (w : Array UInt32) (i : Nat) : Array UInt32 :=
  if 16 ≤ i then w.push (nextWord (read w (i-16)) (read w (i-7))
    (read w (i-15)) (read w (i-2))) else w

def schedule (input : Vector UInt32 16) (n : Nat) :=
  (List.range n).foldl expand input.toArray

def mix (s : Words) (k w : UInt32) : Words :=
  let a := ops.xor (ops.xor (ops.rotate s.a 2) (ops.rotate s.a 13)) (ops.rotate s.a 22)
  let e := ops.xor (ops.xor (ops.rotate s.e 6) (ops.rotate s.e 11)) (ops.rotate s.e 25)
  let t1 := ops.add (ops.add (ops.add s.h e) (ops.choose s.e s.f s.g)) (ops.add k w)
  let t2 := ops.add a (ops.majority s.a s.b s.c)
  ⟨ops.add t1 t2,s.a,s.b,s.c,ops.add s.d t1,s.e,s.f,s.g⟩

theorem round_eq (w : Array UInt32) (s : Words) (i : Nat) :
    Sha256Core.round ops (w,s) i =
      (expand w i, mix s Sha256Core.constants[i]! (read (expand w i) i)) := rfl

theorem schedule_succ (input : Vector UInt32 16) (i : Nat) :
    schedule input (i+1) = expand (schedule input i) i := by
  simp only [schedule, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem schedule_size (input : Vector UInt32 16) (i : Nat) :
    (schedule input i).size = max 16 i := by
  induction i with
  | zero => exact input.size_toArray
  | succ i ih =>
    rw [schedule_succ, expand]
    split
    · rw [Array.size_push]; omega
    omega

theorem schedule_prefix (input : Vector UInt32 16) {n m i : Nat}
    (within : i < max 16 n) (later : n ≤ m) :
    read (schedule input m) i = read (schedule input n) i := by
  induction m with
  | zero => rw [show n = 0 by omega]
  | succ m ih =>
    by_cases same : n = m+1
    · rw [same]
    have result := ih (by omega)
    rw [schedule_succ, expand]
    split
    · rw [read, Array.getElem?_push, if_neg (by rw [schedule_size]; omega)]
      exact result
    exact result

theorem schedule_initial (input : Vector UInt32 16) :
    schedule input 16 = input.toArray := by
  suffices ∀ n ≤ 16, schedule input n = input.toArray from this 16 (by decide)
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro small
    rw [schedule_succ, expand, if_neg (by omega), ih (by omega)]

theorem schedule_next (input : Vector UInt32 16) (i : Nat) (low : 16 ≤ i) (top : i < 64) :
    let full := schedule input 64
    read full i = nextWord (read full (i-16)) (read full (i-7))
      (read full (i-15)) (read full (i-2)) := by
  dsimp only
  rw [schedule_prefix input (n := i+1) (by omega) (by omega), schedule_succ, expand, if_pos low]
  rw [schedule_prefix input (m := 64) (i := i-16) (n := i) (by omega) (by omega),
    schedule_prefix input (m := 64) (i := i-7) (n := i) (by omega) (by omega),
    schedule_prefix input (m := 64) (i := i-15) (n := i) (by omega) (by omega),
    schedule_prefix input (m := 64) (i := i-2) (n := i) (by omega) (by omega)]
  have size : (schedule input i).size = i := by rw [schedule_size]; omega
  rw [read, Array.getElem?_push, size, if_pos rfl]
  rfl

def roundState (s : Words) (w : Array UInt32) (n : Nat) :=
  (List.range n).foldl (fun a i => mix a Sha256Core.constants[i]! (read w i)) s

theorem roundState_succ (s : Words) (w : Array UInt32) (i : Nat) :
    roundState s w (i+1) = mix (roundState s w i) Sha256Core.constants[i]! (read w i) := by
  simp only [roundState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

def accumulate (s t : Words) : Words :=
  ⟨ops.add s.a t.a, ops.add s.b t.b, ops.add s.c t.c, ops.add s.d t.d,
   ops.add s.e t.e, ops.add s.f t.f, ops.add s.g t.g, ops.add s.h t.h⟩

theorem step_eq (s : Words) (input : Vector UInt32 16) :
    Extensions.StreamingSha.step s input = accumulate s (roundState s (schedule input 64) 64) := by
  have invariant (n : Nat) (limit : n ≤ 64) :
      (List.range n).foldl (Sha256Core.round ops) (input.toArray,s) =
        (schedule input n, roundState s (schedule input 64) n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        round_eq, roundState_succ, ← schedule_succ,
        schedule_prefix input (n := n+1) (i := n) (by omega) limit]
  have same := congrArg Prod.snd (invariant 64 (by decide))
  change ((List.range 64).foldl (Sha256Core.round ops) (input.toArray,s)).2 =
    roundState s (schedule input 64) 64 at same
  exact congrArg (accumulate s) same

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha
