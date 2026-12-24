import RegScript.RV64

/-! Whole linked images. Branches use word indices relative to the
image. PC-relative arithmetic and link registers use byte addresses.
There is no list of trusted call sites or external function summaries. -/
namespace RegScript.RV64

def origin : Nat := 0x10000

def address (pc : Nat) := origin + 4 * pc

/-- JALR clears bit zero. Bit one must also be zero for RV64IM.
An aligned jump out of the image exposes the target and register file.
The caller's theorem must show this is the intended return address. -/
def dispatch (words target : Nat) (r : Registers)
    (next : Nat → Registers → Trace) : Trace :=
  if target % 4 ≠ 0 then .fault
  else if origin ≤ target ∧ target < address words then
    next ((target - origin) / 4) r
  else .tail target r

def linkedStep (m : Alu) (words : Nat) (ins : Insn) (pc : Nat) (r : Registers)
    (next : Nat → Registers → Trace) : Trace :=
  let .mk op d a b := ins
  let link := if d = 0 then r else put r d (address (pc+1))
  match op with
  | .ret => dispatch words (jalrTarget (r 1) 0) r next
  | .tail => dispatch words (jalrTarget (get r a) 0) r next
  | .jalr => dispatch words (jalrTarget (get r a) b) link next
  | .jal => next b link
  | .auipc => next (pc+1) (put r d (auipc (address pc) b))
  | _ => step m ins pc r next

def execute (m : Alu) (code : List Insn) : Nat → Nat → Registers → Trace
  | 0, _, _ => .fault
  | n+1, pc, r =>
    match code[pc]? with
    | none => .fault
    | some ins => linkedStep m code.length ins pc r (execute m code n)

def linked (text : List Nat) (fuel : Nat) (r : Registers) :=
  execute rv (loadLinked text 0) fuel 0 r

/-- Includes the stack pointer, return address, global and thread
pointers, and all callee-saved registers. -/
def Preserved (r s : Registers) : Prop :=
  ∀ i, volatile i = false → s i = r i

def Returned (r : Registers) (result : Nat) : Trace → Prop
  | .tail target s => target = r 1 ∧ s 10 = result ∧ Preserved r s
  | _ => False

theorem Preserved.refl (r : Registers) : Preserved r r := fun _ _ => rfl

theorem Preserved.trans {r s t : Registers} (rs : Preserved r s) (st : Preserved s t) :
    Preserved r t := fun i h => (st i h).trans (rs i h)

theorem Preserved.put_reg (r : Registers) (d v : Nat) (ok : volatile d = true) :
    Preserved r (put r d v) := by
  intro i hi
  rw [put]
  exact if_neg (by intro h; subst i; rw [ok] at hi; contradiction)

theorem target_aligned {a : Nat} (word : a < 2^64) (aligned : a % 4 = 0) :
    jalrTarget a 0 = a := by
  have low : a = (a / 2) <<< 1 := by rw [Nat.shiftLeft_eq]; omega
  have high : a / 2 < 2^63 := by omega
  rw [jalrTarget, show add a 0 = a by simp [add, Nat.mod_eq_of_lt word],
    show (2^64-2 : Nat) = (2^63 - 1) <<< 1 by decide]
  conv => lhs; lhs; rw [low]
  rw [← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_of_lt_two_pow high, ← low]

/-- The only semantic difference for ordinary branch instructions in
a relocated leaf is the absolute word index of their target. -/
def relocate (base : Nat) : Insn → Insn
  | .mk op d a b =>
    match op with
    | .jump | .beq | .bne | .blt | .bge | .bltu | .bgeu => .mk op (base+d) a b
    | _ => .mk op d a b

private def allowed : Insn → Bool
  | .mk op d _ _ =>
    match op with
    | .jump | .beq | .bne | .blt | .bge | .bltu | .bgeu
    | .sb | .sh | .sw | .sd | .ret => true
    | .tail | .jal | .jalr | .auipc | .illegal => false
    | _ => volatile d

private def checkAt (base : Nat) : List Insn → List Insn → Bool
  | [], _ => true
  | _::_, [] => false
  | i::leaf, j::image => allowed i && decide (j = relocate base i) && checkAt base leaf image

def embedded (leaf image : List Insn) (base : Nat) :=
  checkAt base leaf (image.drop base)

private theorem fetchAt {leaf suffix : List Insn} {base pc : Nat} {i : Insn}
    (ok : checkAt base leaf suffix = true) (atPC : leaf[pc]? = some i) :
    allowed i = true ∧ suffix[pc]? = some (relocate base i) := by
  induction leaf generalizing suffix pc with
  | nil => simp at atPC
  | cons x xs ih =>
    cases suffix with
    | nil => simp [checkAt] at ok
    | cons y ys =>
      simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at ok
      cases pc with
      | zero =>
        simp at atPC
        subst x
        exact ⟨ok.1.1, congrArg some ok.1.2⟩
      | succ k => exact ih (suffix := ys) (pc := k) ok.2 atPC

private theorem fetch {leaf image : List Insn} {base pc : Nat} {i : Insn}
    (ok : embedded leaf image base = true) (atPC : leaf[pc]? = some i) :
    allowed i = true ∧ image[base+pc]? = some (relocate base i) := by
  obtain ⟨legal, inside⟩ := fetchAt ok atPC
  exact ⟨legal, by simpa only [List.getElem?_drop] using inside⟩

/-- Follow the callee's events and stop at its continuation. Unlike
`reaches`, this permits a load or store immediately after the return. -/
def Trace.prefix : Trace → List Event → (Trace → Prop) → Prop
  | t, [], finish => finish t
  | .read n a k, .read m b v :: rest, finish =>
    n = m ∧ a = b ∧ v < 2^(8*n) ∧ (k v).prefix rest finish
  | .write n a x k, .write m b v :: rest, finish =>
    n = m ∧ a = b ∧ x = v ∧ k.prefix rest finish
  | _, _, _ => False

theorem Trace.prefix_reaches {t : Trace} {es rest : List Event} {finish : Trace → Prop}
    (h : t.prefix es (fun next => next.reaches rest finish)) :
    t.reaches (es ++ rest) finish := by
  induction es generalizing t with
  | nil => simpa only [Trace.prefix, List.nil_append] using h
  | cons e es ih =>
    cases e <;> cases t <;> simp only [Trace.prefix] at h <;> try contradiction
    all_goals exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩

/-- Compare a leaf trace with the beginning of a longer execution.
An event path selects its continuation index. Use a singleton for
fixed fuel, or the exact number of steps for a bounded segment. -/
private def Extends {ι : Type} (finish : Trace → Prop) (value : Nat)
    (a : Trace) (b : ι → Trace) : Prop :=
  ∀ es, a.matches es value → ∃ j, (b j).prefix es finish

private theorem Extends.read {ι : Type} {finish value n a} {f : Nat → Trace} {g : ι → Nat → Trace}
    (resume : ∀ v, Extends finish value (f v) (fun j => g j v)) :
    Extends finish value (.read n a f) (fun j => .read n a (g j)) := by
  intro es ok
  cases es with
  | nil => contradiction
  | cons e es =>
    cases e with
    | write => contradiction
    | read _ _ v =>
      obtain ⟨width, addr, bound, more⟩ := ok
      obtain ⟨j, proof⟩ := resume v es more
      exact ⟨j, width, addr, bound, proof⟩

private theorem Extends.write {ι : Type} {finish value n a v} {f : Trace} {g : ι → Trace}
    (next : Extends finish value f g) :
    Extends finish value (.write n a v f) (fun j => .write n a v (g j)) := by
  intro es ok
  cases es with
  | nil => contradiction
  | cons e es =>
    cases e with
    | read => contradiction
    | write =>
      obtain ⟨width, addr, val, more⟩ := ok
      obtain ⟨j, proof⟩ := next es more
      exact ⟨j, width, addr, val, proof⟩

set_option maxHeartbeats 1200000 in
private theorem extend_step {ι : Type} {base pc words value : Nat} {r : Registers} {i : Insn}
    {next : Nat → Registers → Trace} {follow : ι → Nat → Registers → Trace} {finish}
    (ok : allowed i = true)
    (done : r 10 = value → ∃ k, finish (dispatch words (jalrTarget (r 1) 0) r (follow k)))
    (cont : ∀ j s, Preserved r s → Extends finish value (next j s) (fun k => follow k (base+j) s)) :
    Extends finish value (step rv i pc r next)
      (fun k => linkedStep rv words (relocate base i) (base+pc) r (follow k)) := by
  obtain ⟨op,d,a,b⟩ := i
  cases op <;> simp only [allowed, Bool.false_eq_true, relocate, linkedStep, step,
    Nat.add_assoc] at ok ⊢
  case ret =>
    intro es proof
    cases es with
    | nil => simpa only [Trace.prefix] using done proof
    | cons => contradiction
  all_goals first
    | contradiction
    | exact cont _ _ (.refl r)
    | exact cont _ _ (.put_reg _ _ _ ok)
    | exact Extends.read (fun _ => cont _ _ (.put_reg _ _ _ ok))
    | exact Extends.write (cont _ _ (.refl r))
    | split <;> exact cont _ _ (.refl r)

theorem compose_prefix {leaf image : List Insn} {base pc n spare value : Nat} {r : Registers}
    {events : List Event} {finish : Trace → Prop}
    (link : embedded leaf image base = true)
    (proof : (run rv leaf n pc r).matches events value)
    (after : ∀ s k, spare ≤ k → Preserved r s → s 10 = value →
      finish (dispatch image.length (jalrTarget (s 1) 0) s (execute rv image k))) :
    (execute rv image (n + spare) (base+pc) r).prefix events finish := by
  induction n generalizing pc r events with
  | zero => cases events <;> contradiction
  | succ n ih =>
    rw [run] at proof
    cases atPC : leaf[pc]? with
    | none => rw [atPC] at proof; cases events <;> contradiction
    | some i =>
      obtain ⟨ok, located⟩ := fetch link atPC
      rw [atPC] at proof
      rw [Nat.succ_add, execute, located]
      have path := extend_step (follow := fun _ : Unit => execute rv image (n+spare))
        (finish := finish) (next := run rv leaf n) (base := base) (pc := pc) (words := image.length)
        (r := r) (value := value) ok
        (fun v => ⟨(), after r _ (by omega) (.refl r) v⟩)
        (fun _ _ save _ segment =>
          ⟨(), ih segment (fun t k enough safe => after t k enough (save.trans safe))⟩)
        events proof
      exact path.choose_spec

/-- Stop at the actual return, even if the leaf has shorter paths
than its fuel bound. Each executed instruction comes from the
relocated image. The caller supplies the zero-step continuation. -/
theorem compose_steps {leaf image : List Insn} {base pc n value : Nat} {r : Registers}
    {events : List Event} {finish : Trace → Prop}
    (runAt : Nat → Nat → Registers → Trace)
    (step : ∀ k j s, runAt (k+1) j s =
      match image[j]? with
      | none => .fault
      | some i => linkedStep rv image.length i j s (runAt k))
    (link : embedded leaf image base = true)
    (proof : (run rv leaf n pc r).matches events value)
    (after : ∀ s, Preserved r s → s 10 = value →
      finish (dispatch image.length (jalrTarget (s 1) 0) s (runAt 0))) :
    ∃ k, 0 < k ∧ k ≤ n ∧ (runAt k (base+pc) r).prefix events finish := by
  induction n generalizing pc r events with
  | zero => cases events <;> contradiction
  | succ n ih =>
    rw [run] at proof
    cases atPC : leaf[pc]? with
    | none => rw [atPC] at proof; cases events <;> contradiction
    | some i =>
      obtain ⟨ok, located⟩ := fetch link atPC
      rw [atPC] at proof
      have cont : ∀ j s, Preserved r s →
          Extends finish value (run rv leaf n j s) (fun k : Fin (n+1) => runAt k.val (base+j) s) := by
        intro j s save es segment
        obtain ⟨k, _, bound, path⟩ :=
          ih segment (fun t safe => after t (save.trans safe))
        exact ⟨⟨k, Nat.lt_succ_of_le bound⟩, path⟩
      obtain ⟨k, path⟩ := extend_step (follow := fun j : Fin (n+1) => runAt j.val)
        (words := image.length) (pc := pc) ok
        (fun v => ⟨⟨0, Nat.zero_lt_succ n⟩, after r (.refl r) v⟩) cont events proof
      refine ⟨k.val+1, Nat.zero_lt_succ _, k.isLt, ?_⟩
      rw [step, located]
      exact path

/-- Compose a proved leaf with an arbitrary linked continuation. The
callee consumes at most its own fuel bound. Any unused instructions
remain available to the caller. The continuation must tolerate every
choice of caller-saved registers consistent with the result. -/
theorem compose {leaf image : List Insn} {base pc n spare value : Nat} {r : Registers}
    {events rest : List Event} {finish : Trace → Prop}
    (link : embedded leaf image base = true)
    (proof : (run rv leaf n pc r).matches events value)
    (after : ∀ s k, spare ≤ k → Preserved r s → s 10 = value →
      (dispatch image.length (jalrTarget (s 1) 0) s (execute rv image k)).reaches rest finish) :
    (execute rv image (n + spare) (base+pc) r).reaches (events ++ rest) finish := by
  exact Trace.prefix_reaches (compose_prefix link proof after)

end RegScript.RV64
