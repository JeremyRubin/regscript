import Link.Step

/-! Follow any linked run to its transfer outside the image. Fuel counts
retired instructions. The final instruction is itself fetched, decoded,
executed and retired. A fault or exhausted execution has no exit. -/
namespace RegScript.RV64.SailProof.Link

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions LeanRV64D.Functions.Flat

noncomputable section

def retire (op : instruction) : SailM ExecutionResult := do
  set_next_pc ((← get_arch_pc ()) + 4)
  match ← execute_flat op with
  | .Retire_Success () =>
    tick_pc ()
    pure RETIRE_SUCCESS
  | failure => pure failure

inductive Runs (text : List Nat) : Nat → Cpu → Cpu → Prop where
  | last {n s t i op} : Fetch loadLinked text s i op →
      retire op s = .ok RETIRE_SUCCESS t → Runs text (n+1) s t
  | more {n s t u i op} : Fetch loadLinked text s i op →
      retire op s = .ok RETIRE_SUCCESS t → Runs text n t u → Runs text (n+1) s u

private theorem retirement {pc : Nat} {s t : Cpu} {op : instruction} {next : Word}
    {r r' : Registers} (h : Ready s r (ptr pc))
    (exec : execute_flat op (setReg s .nextPC (ptr (pc+1))) = .ok RETIRE_SUCCESS t)
    (post : Staged t r' (ptr pc) next) :
    retire op s = .ok RETIRE_SUCCESS (setReg t .PC next) := by
  have stage (p : Word) : set_next_pc p s = .ok () (setReg s .nextPC p) := rfl
  simp only [retire, get_arch_pc, Bind.bind, EStateM.bind, read_of_get h.here, ptr_add,
    stage, exec, RETIRE_SUCCESS, post.tick.1]
  rfl

def Fetches (text : List Nat) : Prop :=
  ∀ {s r pc i}, Ready s r (ptr pc) → (loadLinked text 0)[pc]? = some i →
    ∃ op, toSail pc i = some op ∧ Fetch loadLinked text s i op

def Simulates (text : List Nat) (fuel : Nat) (s : Cpu) (domain : Nat → Prop)
    (exit : Exit) : Prop :=
  ∃ t, Runs text fuel s t ∧ Ready t exit.regs (BitVec.ofNat 64 exit.target) ∧
    Covers t exit.ram domain

/-- Local lookups can exclude data and other sections. Each fetch
    must still use the full image at the original program counter. -/
theorem simulate_section {text : List Nat} {pc fuel : Nat} {r : Registers} {m : RAM}
    {s : Cpu} {domain : Nat → Prop} {exit : Exit}
    (lookup : Nat → Option Insn) (words : Nat) (runAt : Nat → Next)
    (step : ∀ n pc r, runAt (n+1) pc r =
      match lookup pc with
      | none => .fault
      | some i => linkedStep rv words i pc r (runAt n))
    (stop : ∀ {pc r m}, Reaches domain (runAt 0 pc r) m exit → exit = ⟨address pc, r, m⟩)
    (positive : 0 < fuel)
    (fetch : ∀ {s r pc i}, Ready s r (ptr pc) → lookup pc = some i →
      address (pc+1) < 2^64 ∧ ∃ op, toSail pc i = some op ∧ Fetch loadLinked text s i op)
    (instructions : ∀ {pc i op}, toSail pc i = some op → Sound pc i op)
    (h : Ready s r (ptr pc)) (ram : Covers s m domain)
    (run : Reaches domain (runAt fuel pc r) m exit) :
    Simulates text fuel s domain exit := by
  induction fuel generalizing pc r s m with
  | zero => omega
  | succ n ih =>
    rw [step] at run
    cases atPC : lookup pc with
    | none =>
      rw [atPC] at run
      cases run.result
    | some i =>
      rw [atPC] at run
      obtain ⟨next, op, decoded, word⟩ := fetch h atPC
      obtain ⟨t, exec, done | more⟩ := (instructions decoded).step next
        (h.stage _) (ram.same rfl) run
      · obtain ⟨done, mem⟩ := done
        exact ⟨_, .last word (retirement h exec done), done.tick.2, mem.same rfl⟩
      · obtain ⟨q, r', m', post, mem, rest⟩ := more
        by_cases zero : n = 0
        · subst n
          rw [stop rest]
          exact ⟨_, .last word (retirement h exec post), post.tick.2, mem.same rfl⟩
        obtain ⟨u, steps, final, bytes⟩ := ih (by omega) post.tick.2 (mem.same rfl) rest
        exact ⟨u, .more word (retirement h exec post) steps, final, bytes⟩

theorem simulate_steps {text : List Nat} {pc fuel : Nat} {r : Registers} {m : RAM}
    {s : Cpu} {domain : Nat → Prop} {exit : Exit}
    (runAt : Nat → Next)
    (step : ∀ n pc r, runAt (n+1) pc r =
      match (loadLinked text 0)[pc]? with
      | none => .fault
      | some i => linkedStep rv (loadLinked text 0).length i pc r (runAt n))
    (stop : ∀ {pc r m}, Reaches domain (runAt 0 pc r) m exit → exit = ⟨address pc, r, m⟩)
    (positive : 0 < fuel)
    (fetch : Fetches text)
    (instructions : ∀ {pc i op}, toSail pc i = some op → Sound pc i op)
    (fits : address (loadLinked text 0).length < 2^64)
    (h : Ready s r (ptr pc)) (ram : Covers s m domain)
    (run : Reaches domain (runAt fuel pc r) m exit) :
    Simulates text fuel s domain exit := by
  refine simulate_section (fun pc => (loadLinked text 0)[pc]?) (loadLinked text 0).length
    runAt step stop positive ?_ instructions h ram run
  intro s r pc i ready atPC
  have bound := (List.getElem?_eq_some_iff.mp atPC).choose
  exact ⟨by unfold address at *; omega, fetch ready atPC⟩

theorem simulate {text : List Nat} {pc fuel : Nat} {r : Registers} {m : RAM}
    {s : Cpu} {domain : Nat → Prop} {exit : Exit}
    (fetch : Fetches text)
    (instructions : ∀ {pc i op}, toSail pc i = some op → Sound pc i op)
    (fits : address (loadLinked text 0).length < 2^64)
    (h : Ready s r (ptr pc)) (ram : Covers s m domain)
    (run : Reaches domain (execute rv (loadLinked text 0) fuel pc r) m exit) :
    Simulates text fuel s domain exit := by
  have positive : 0 < fuel := by
    cases fuel with
    | zero => cases run.result
    | succ => omega
  exact simulate_steps (execute rv (loadLinked text 0)) (fun _ _ _ => rfl)
    (fun path => by cases path.result) positive fetch instructions fits h ram run

theorem Runs.weaken {text : List Nat} {n : Nat} {s t : Cpu}
    (run : Runs text n s t) (k : Nat) : Runs text (k+n) s t := by
  induction run with
  | last f e => rw [Nat.add_succ]; exact .last f e
  | more f e _ ih => rw [Nat.add_succ]; exact .more f e ih

theorem Runs.append {text : List Nat} {n k : Nat} {s t u : Cpu}
    (first : Runs text n s t) (second : Runs text k t u) : Runs text (n+k) s u := by
  induction first with
  | last fetch exec =>
    rw [Nat.succ_add]
    exact .more fetch exec (second.weaken _)
  | more fetch exec _ ih =>
    rw [Nat.succ_add]
    exact .more fetch exec (ih second)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
