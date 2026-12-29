import RegScript.Nano.Base
import RegScript.BoundedFold

namespace RegScript.NanoBase.CPU

/-- One instruction per public clock. The only conditional control
operation reads one bit and inhibits a fixed number of following slots. -/
inductive Op (n : Nat) where
  | idle
  | reject
  | literal (dst : Fin n) (value : Bool)
  | nand (dst left right : Fin n)
  | inhibit (test : Fin n) (slots : Nat)
  | skip (slots : Nat)

structure ROM (n : Nat) where
  cycles : Nat
  fetch : Nat → Op n

structure State (n : Nat) where
  delay : Nat
  data : Option (Frame n)

def step (s : State n) (op : Op n) : State n :=
  match s with
  | ⟨k+1, f⟩ => ⟨k,f⟩
  | ⟨0, none⟩ => s
  | ⟨0, some f⟩ =>
    match op with
    | .idle => s
    | .reject => ⟨0, none⟩
    | .literal d v => ⟨0, some (fun i => if i = d then v else f i)⟩
    | .nand d a b => ⟨0, some (fun i => if i = d then !(f a && f b) else f i)⟩
    | .inhibit test k => ⟨if f test then 0 else k, some f⟩
    | .skip k => ⟨k, some f⟩

def drive (fetch : Nat → Op n) : Nat → State n → State n
  | 0, s => s
  | k+1, s => drive (fun i => fetch (i+1)) k (step s (fetch 0))

def ROM.execute (r : ROM n) := drive r.fetch r.cycles

def ROM.one (op : Op n) : ROM n := ⟨1, fun _ => op⟩

def ROM.seq (a b : ROM n) : ROM n :=
  ⟨a.cycles + b.cycles, fun i => if i < a.cycles then a.fetch i else b.fetch (i-a.cycles)⟩

def ROM.loop (count : Nat) (a : ROM n) : ROM n :=
  ⟨count * a.cycles, fun i => a.fetch (i % a.cycles)⟩

def ROM.branch (i : Fin n) (a b : ROM n) : ROM n :=
  (one (.inhibit i (a.cycles+1))).seq (a.seq ((one (.skip b.cycles)).seq b))

def compile : Body n → ROM n
  | .skip => .one .idle
  | .reject => .one .reject
  | .nand d a b => .one (.nand d a b)
  | .literal d v => .one (.literal d v)
  | .seq a b => (compile a).seq (compile b)
  | .branch i a b => .branch i (compile a) (compile b)
  | .repeatN k a => .loop k (compile a)

theorem drive_congr (a b : Nat → Op n) (k : Nat) (eq : ∀ i, i < k → a i = b i)
    (s : State n) : drive a k s = drive b k s := by
  induction k generalizing a b s with
  | zero => rfl
  | succ k ih =>
    rw [drive, drive, eq 0 (by omega)]
    exact ih _ _ (fun i h => eq (i+1) (by omega)) _

theorem drive_add (a : Nat → Op n) (k l : Nat) (s : State n) :
    drive a (k+l) s = drive (fun i => a (i+k)) l (drive a k s) := by
  induction k generalizing a s with
  | zero => simp [drive]
  | succ k ih =>
    rw [Nat.succ_add, drive, drive, ih]
    simp only [Nat.add_assoc]

theorem ROM.seq_eq (a b : ROM n) (s : State n) :
    (a.seq b).execute s = b.execute (a.execute s) := by
  unfold execute seq
  rw [drive_add]
  simp only [Nat.not_lt_of_le (Nat.le_add_left _ _), ↓reduceIte, Nat.add_sub_cancel]
  exact congrArg (drive b.fetch b.cycles) (drive_congr _ a.fetch _ (fun i h => if_pos h) s)

theorem ROM.loop_eq (a : ROM n) (k : Nat) (s : State n) :
    (loop (k+1) a).execute s = (loop k a).execute (a.execute s) := by
  unfold execute loop
  simp only [Nat.succ_mul, Nat.add_comm (k*a.cycles) a.cycles]
  rw [drive_add]
  simp only [Nat.add_mod_right]
  exact congrArg (drive _ _) (drive_congr _ a.fetch _
    (fun i h => congrArg a.fetch (Nat.mod_eq_of_lt h)) s)

theorem ROM.delay (a : ROM n) (k : Nat) (f : Option (Frame n)) :
    a.execute ⟨a.cycles+k,f⟩ = ⟨k,f⟩ := by
  obtain ⟨count,fetch⟩ := a
  change drive fetch count ⟨count+k,f⟩ = _
  induction count generalizing fetch with
  | zero => simp [drive]
  | succ count ih =>
    rw [Nat.succ_add, drive]
    exact ih _

theorem ROM.failed (a : ROM n) : a.execute ⟨0,none⟩ = ⟨0,none⟩ := by
  obtain ⟨count,fetch⟩ := a
  change drive fetch count _ = _
  induction count generalizing fetch with
  | zero => rfl
  | succ count ih => rw [drive]; exact ih _

theorem compile_eq (code : Body n) (f : Frame n) :
    (compile code).execute ⟨0,some f⟩ = ⟨0,run code f⟩ := by
  induction code generalizing f with
  | seq a b ha hb =>
    rw [compile, ROM.seq_eq, ha, run]
    cases run a f with
    | none => exact ROM.failed _
    | some g => exact hb g
  | branch i a b ha hb =>
    rw [compile, ROM.branch, ROM.seq_eq, ROM.seq_eq, ROM.seq_eq, run]
    change (compile b).execute (step ((compile a).execute
      ⟨if f i then 0 else (compile a).cycles+1, some f⟩) (.skip (compile b).cycles)) = _
    cases f i with
    | false => rw [if_neg (by decide), ROM.delay]; exact hb f
    | true =>
      rw [if_pos rfl, ha, if_pos rfl]
      cases run a f with
      | none => exact ROM.failed _
      | some g => exact ROM.delay _ 0 _
  | repeatN k a ha =>
    rw [compile, run]
    induction k generalizing f with
    | zero => simp only [ROM.execute, ROM.loop, Nat.zero_mul, drive]; rfl
    | succ k ih =>
      rw [ROM.loop_eq, ha, foldM_uniform_succ]
      cases run a f with
      | none => exact ROM.failed _
      | some g => exact ih g
  | _ => rfl

def Op.slots : Op n → Nat
  | .skip k | .inhibit _ k => k
  | _ => 0

def ROM.Fits (r : ROM n) : Prop := ∀ i, i < r.cycles → (r.fetch i).slots ≤ r.cycles

private theorem seq_bound {a b : ROM n} {limit : Nat}
    (ha : ∀ i, i < a.cycles → (a.fetch i).slots ≤ limit)
    (hb : ∀ i, i < b.cycles → (b.fetch i).slots ≤ limit) :
    ∀ i, i < (a.seq b).cycles → ((a.seq b).fetch i).slots ≤ limit := by
  intro i hi
  simp only [ROM.seq] at hi ⊢
  split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

theorem fits (c : Body n) : (compile c).Fits := by
  induction c with
  | seq a b ha hb =>
    rw [compile]
    exact seq_bound (fun i h => Nat.le_trans (ha i h) (Nat.le_add_right ..))
      (fun i h => Nat.le_trans (hb i h) (Nat.le_add_left ..))
  | branch i a b ha hb =>
    rw [compile, ROM.branch]
    apply seq_bound
    · simp [ROM.one, ROM.seq, Op.slots]; omega
    apply seq_bound
    · intro j h
      exact Nat.le_trans (ha j h) (by simp only [ROM.seq, ROM.one]; omega)
    apply seq_bound
    · simp [ROM.one, ROM.seq, Op.slots]; omega
    · intro j h
      exact Nat.le_trans (hb j h) (by simp only [ROM.seq, ROM.one]; omega)
  | repeatN k a ha =>
    intro i hi
    simp only [compile, ROM.loop] at hi ⊢
    have pos := Nat.pos_of_ne_zero (show (compile a).cycles ≠ 0 by
      intro h; simp [h] at hi)
    exact Nat.le_trans (ha _ (Nat.mod_lt i pos))
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by intro h; simp [h] at hi)))
  | _ => intro i _; exact Nat.zero_le _

end RegScript.NanoBase.CPU
