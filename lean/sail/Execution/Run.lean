import Execution.Control
import SailImages
import RegScript.RVLinked

/-! A fetch and retirement relation for leaf images. The fetch witness
checks both directions at the actual Sail state, including decoding
priority. Retirement uses the pinned handlers and PC effects. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions

noncomputable section

def ptr (pc : Nat) : Word := BitVec.ofNat 64 (address pc)

def retInsn := Insn.mk .ret 0 0 0

def Fetch (loader : List Nat → Nat → List Insn) (bytes : List Nat) (s : Cpu) (i : Insn) (op : instruction) : Prop :=
  ∃ pc w, address pc < 2^64 ∧ get_arch_pc () s = .ok (ptr pc) s ∧
    (loader bytes 0)[pc]? = some i ∧ toSail pc i = some op ∧
    wordAt bytes pc = some w ∧ encdec_forwards op s = .ok (BitVec.ofNat 32 w) s ∧
    ∀ rest, decode_through_divw currentlyEnabled (BitVec.ofNat 32 w) rest s = .ok op s

def retire (op : instruction) : SailM ExecutionResult := do
  set_next_pc ((← get_arch_pc ()) + 4)
  match ← execute_subset op with
  | .Retire_Success () =>
    tick_pc ()
    pure RETIRE_SUCCESS
  | failure => pure failure

/-- Fuel bounds the number of retired instructions, including RET. -/
inductive Runs (bytes : List Nat) : Nat → Cpu → Cpu → Prop where
  | done {n s t op} : Fetch load bytes s retInsn op →
      retire op s = .ok RETIRE_SUCCESS t → Runs bytes (n+1) s t
  | more {n s t u i op} : i ≠ retInsn → Fetch load bytes s i op →
      retire op s = .ok RETIRE_SUCCESS t → Runs bytes n t u → Runs bytes (n+1) s u

/-- A non-returning instruction must produce the same successor for
*every* continuation of the RV64 model. -/
def Successor (pc : Nat) (i : Insn) (r : Registers) (t : Cpu) : Prop :=
  if i = retInsn then Staged t r (ptr pc) (BitVec.ofNat 64 (r 1))
  else ∃ q r', Staged t r' (ptr pc) (ptr q) ∧ Preserved r r' ∧
    ∀ k, step rv i pc r k = k q r'

structure Correct (pc : Nat) (op : instruction) (i : Insn) : Prop where
  effect : ∀ {s r}, Staged s r (ptr pc) (ptr (pc+1)) → r 1 % 4 = 0 →
    ∃ t, execute_subset op s = .ok RETIRE_SUCCESS t ∧ t.mem = s.mem ∧ Successor pc i r t

def Checked : Nat → List Insn → Prop
  | _, [] => True
  | pc, i::rest =>
    (match toSail pc i with
     | some op => Correct pc op i
     | none => False) ∧ Checked (pc+1) rest

theorem Checked.lookup {n pc : Nat} {code : List Insn} {i : Insn}
    (ok : Checked pc code) (atPC : code[n]? = some i) :
    ∃ op, toSail (pc+n) i = some op ∧ Correct (pc+n) op i := by
  induction n generalizing pc code with
  | zero =>
    cases code with
    | nil => simp at atPC
    | cons a rest =>
      obtain rfl := Option.some.inj atPC
      have head := ok.1
      split at head
      · exact ⟨_, by assumption, head⟩
      · contradiction
  | succ n ih =>
    cases code with
    | nil => simp at atPC
    | cons a rest =>
      rw [show pc + (n+1) = pc+1+n by omega]
      exact ih (pc := pc+1) (code := rest) ok.2 atPC

variable {pc : Nat} {s t : Cpu} {r : Registers} {op : instruction}

theorem Encodes.at_state {w : Nat} {i : Insn} (p : Profile s) (h : Encodes pc i w)
    (decoded : toSail pc i = some op) :
    encdec_forwards op s = .ok (BitVec.ofNat 32 w) s := by
  simp only [Encodes, decoded] at h
  split at h <;> first | exact h s p.enabled | (rw [h]; rfl)

theorem ptr_add (pc : Nat) : ptr pc + 4 = ptr (pc+1) := by
  change BitVec.ofNat 64 (address pc) + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add, show address pc + 4 = address (pc+1) by unfold address; omega]
  rfl

private theorem retirement {next : Word} {r' : Registers} (h : Ready s r (ptr pc))
    (exec : execute_subset op (setReg s .nextPC (ptr (pc+1))) = .ok RETIRE_SUCCESS t)
    (post : Staged t r' (ptr pc) next) :
    retire op s = .ok RETIRE_SUCCESS (setReg t .PC next) := by
  have stage (p : Word) : set_next_pc p s = .ok () (setReg s .nextPC p) := rfl
  simp only [retire, get_arch_pc, Bind.bind, EStateM.bind, read_of_get h.here, ptr_add,
    stage, exec, RETIRE_SUCCESS, post.tick.1]
  rfl

/-- Successful return includes the ABI result, all nonvolatile registers,
the caller's PC and the entire initial Sail data memory. -/
def Returns (bytes : List Nat) (fuel : Nat) (s : Cpu) (r : Registers) (result : Nat) : Prop :=
  ∃ t r', Runs bytes fuel s t ∧ t.mem = s.mem ∧ Ready t r' (BitVec.ofNat 64 (r 1)) ∧
    Preserved r r' ∧ r' 10 = result

theorem simulate {bytes : List Nat} {fuel result : Nat}
    (encoded : RoundTrips load bytes) (fits : address (load bytes 0).length < 2^64)
    (checked : Checked 0 (load bytes 0)) (entry : Ready s r (ptr pc))
    (aligned : r 1 % 4 = 0) (trace : (run rv (load bytes 0) fuel pc r).matches [] result) :
    Returns bytes fuel s r result := by
  induction fuel generalizing s pc r with
  | zero => exact False.elim trace
  | succ n ih =>
    rw [run] at trace
    cases atPC : (load bytes 0)[pc]? with
    | none => rw [atPC] at trace; exact False.elim trace
    | some i =>
      rw [atPC] at trace
      obtain ⟨op, decode, correct⟩ := Checked.lookup checked atPC
      rw [Nat.zero_add] at decode correct
      obtain ⟨w, word, enc, dec⟩ := encoded.lookup atPC
      simp only [decode] at dec
      have bound := (List.getElem?_eq_some_iff.mp atPC).choose
      have fetch : Fetch load bytes s i op := ⟨pc, w, by unfold address at *; omega,
        read_of_get entry.here, atPC, decode, word, enc.at_state entry.toProfile decode,
        fun rest => dec s rest entry.toProfile⟩
      obtain ⟨t, exec, mem, succ⟩ := correct.effect (entry.stage _) aligned
      unfold Successor at succ
      split at succ
      · subst i
        exact ⟨_, r, .done fetch (retirement entry exec succ), mem, succ.tick.2,
          fun _ _ => rfl, trace⟩
      · rename_i ne
        obtain ⟨q, r', post, preserved, same⟩ := succ
        change (step rv i pc r (run rv (load bytes 0) n)).matches [] result at trace
        rw [same] at trace
        have ra := preserved 1 rfl
        obtain ⟨u, final, steps, memory, ready, abi, value⟩ :=
          ih post.tick.2 (ra ▸ aligned) trace
        rw [ra] at ready
        exact ⟨u, final, .more ne fetch (retirement entry exec post) steps, memory.trans mem,
          ready, fun j hj => (abi j hj).trans (preserved j hj), value⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
