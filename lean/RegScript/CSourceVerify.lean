import RegScript.CSourceAdmission
import RegScript.CSourcePasses
import RegScript.NativeMachine

namespace RegScript.CSource.Verify
open Host Native VM Driver

private structure Tail where
  streamItem : Nat
  initialWork : Nat

private def Tail.lines (b : Tail) (clear max32 max16 : String) : List String := [
  "    Machine m = {.w = w, .v = v, .stream = {items[" ++ toString b.streamItem ++
    "], 0}, .site = " ++ max32 ++ ", .free_head = " ++ max16 ++ ", .curve = {.id = 1, .width = 66}};",
  "    m.result.remaining = " ++ toString b.initialWork ++ "U + (uint32_t)physical;",
  "    Outcome status = walk(&m, program, 1, ((void *)0));",
  "    _Bool valid = status == SUCCESS_MARKER;", "    if (status == COMPLETE) {", clear,
  "        valid = walk(&m, program, 0, ((void *)0)) == COMPLETE && !m.main_count && !m.alt_count && m.stream.pos == m.stream.bytes.len;",
  "    }", "    if (!rs_workspace_finish(w) || !valid)", "        return 0;",
  "    if (result)", "        *result = m.result;", "    return 1;", "}"]

private def clearForms := [
  "        memset(w->length, 0, RS_REGISTERS * sizeof (w->length[0]));",
  "        __builtin___memset_chk(w->length, 0, RS_REGISTERS * sizeof (w->length[0]), __builtin_object_size(w->length, 0));"]

/-- System stdint headers may parenthesize the two maximum-value macros. -/
private def imported : { b : Tail //
    clearForms.any (fun clear => ["4294967295U", "(4294967295U)"].any fun max32 =>
      ["65535", "(65535)"].any fun max16 =>
        (cFunctionLines! "rs_verify").drop 24 == b.lines clear max32 max16) = true } :=
  ⟨⟨0, 571⟩, by decide +kernel⟩

/-- Inactive workspace cells can contain arbitrary bytes left by a previous
call. Named registers become empty only after the scan returns COMPLETE. -/
structure Scratch where
  lengths : Nat → Nat
  order : Nat → Nat
  payload : Nat → Bytes
  registers : Register → Bytes
  digests : Fin 7 → Bytes

def Scratch.start (s : Scratch) (input : Bytes) (work : UInt32) : Resident :=
  let initial := Resident.initial input work s.lengths s.order s.payload s.digests
  {initial with store := {initial.store with registers := s.registers}}

/-- The source memset covers every named register in the logical store. -/
theorem cleared_register_count : Register = Fin (cEnumValue! "RS_REGISTERS") := rfl

def clearRegisters (m : Resident) : Resident :=
  {m with store := {m.store with registers := fun _ => []}}

theorem clear_start (s : Scratch) (input : Bytes) (work : UInt32) :
    clearRegisters (s.start input work) =
      Resident.initial input work s.lengths s.order s.payload s.digests := rfl

/-- Results of the two walk calls in the source. The scan exposes its
machine effects even on markers. Execution projects a non-COMPLETE return
to none because the C short circuit discards its machine on that path. -/
structure Walks where
  scan : Context → Bytes → Resident → Status × Resident
  execute : Context → Bytes → Resident → Option Resident

private def reject : Receipt := ⟨false, 0, 0⟩

private def publish (s : Resident) : Receipt := ⟨true, s.spent, s.remaining⟩

private def walked (walks : Walks) (ctx : Context) (program : Bytes) (m : Resident) : Receipt :=
  let scan := walks.scan ctx program m
  match scan.1 with
  | .marker => publish scan.2
  | .complete =>
    match walks.execute ctx program (clearRegisters scan.2) with
    | some t => if t.store.mainCount = 0 ∧ t.store.altCount = 0 ∧ t.cursor = t.input.length
                then publish t else reject
    | none => reject
  | _ => reject

/-- Project the C return value and the two public work counters with a
present result pointer. finalized is the return of rs_workspace_finish on
this call, including effects of the installed external storage backend. -/
def run (walks : Walks) (scratch : Scratch) (bits : Nat) (dataPresent : Bytes → Bool)
    (auth : Admission.Args → Option Context) (items : List Bytes) (finalized : Bool) : Receipt :=
  match Admission.prepareCall bits dataPresent auth items with
  | none => reject
  | some (physical, ctx) =>
    let work := imported.val.initialWork.toUInt32 + physical.toUInt32
    let m := scratch.start (items[imported.val.streamItem]?.getD []) work
    let result := walked walks ctx (items[1]?.getD []) m
    if finalized then result else reject

/-- Each obligation is scoped to the admitted program, installed host context
and actual initialized machine. The execute call is needed only on complete
preflight. A successful execution must relate its counters, cursor and store
to the reference machine; both sides must reject together. -/
structure Agrees (walks : Walks) (scratch : Scratch) (ctx : Context) (e : Envelope)
    (budget : UInt32) : Prop where
  scan : walks.scan ctx e.program (scratch.start e.stream budget) =
    (scanTag (.ofScan (Wire.scan e.program)), scratch.start e.stream budget)
  execute : ∀ code, Wire.scan e.program = .program code →
    let m := clearRegisters (scratch.start e.stream budget)
    Option.Rel (fun t logical => t.Valid ctx budget ∧ t.view = logical)
      (walks.execute ctx e.program m) (execCode ctx (.start e.program code) code m.view)

private theorem normal_exit {t : Resident} {ctx : Context} {budget : UInt32} (h : t.Valid ctx budget) :
    (if t.store.mainCount = 0 ∧ t.store.altCount = 0 ∧ t.cursor = t.input.length
     then publish t else reject) = Receipt.ofLeaf budget.toNat (VM.finish t.view) := by
  rw [← Resident.finish_view h]
  by_cases clean : t.store.mainCount = 0 ∧ t.store.altCount = 0 ∧ t.cursor = t.input.length
  · have := h.budgetEq
    simp [Resident.finish, clean.1, clean.2.1, clean.2.2, publish, Receipt.ofLeaf]
    omega
  · have bad : ¬ (t.cursor = t.input.length ∧ t.store.mainCount = 0 ∧ t.store.altCount = 0) := by
      exact fun h => clean ⟨h.2.1, h.2.2, h.1⟩
    simp [clean, Resident.finish, bad, reject, Receipt.ofLeaf]

theorem admitted {auth : Envelope → Option Context} {items : List Bytes}
    {e : Envelope} {ctx : Context} (ok : admitEnvelope auth items = some (e, ctx)) :
    items = e.items ∧ witnessSize items ≤ 4000000 := by
  by_cases cap : witnessSize items ≤ 4000000
  · refine ⟨?_, cap⟩
    cases eq : envelope items with
    | none => simp [admitEnvelope, cap, eq, guard] at ok
    | some other =>
      by_cases path : other.siblings.length % 32 = 0 ∧ other.siblings.length ≤ 4096
      · cases aut : auth other <;> simp [admitEnvelope, cap, eq, path, aut, guard] at ok
        exact envelope_eq_some.mp (ok.1 ▸ eq)
      · simp [admitEnvelope, eq, cap, path, guard, failure] at ok
  · simp [admitEnvelope, cap, guard, failure] at ok

private theorem item_views (e : Envelope) :
    e.items[0]?.getD [] = e.stream ∧ e.items[1]?.getD [] = e.program := by
  cases e.payload <;> simp [Envelope.items, leafWitness, *]

theorem run_eq (walks : Walks) (scratch : Scratch)
    (bits : Nat) (abi : bits = 32 ∨ bits = 64) (dataPresent : Bytes → Bool)
    (auth : Admission.Args → Option Context) (items : List Bytes)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true)
    (passes : ∀ e ctx, admitEnvelope (fun e => auth (.ofEnvelope e)) items = some (e, ctx) →
      Agrees walks scratch ctx e ((571 : UInt32) + (witnessSize items).toUInt32)) :
    run walks scratch bits dataPresent auth items true =
      verifyEnvelope (fun e => auth (.ofEnvelope e)) items := by
  unfold run verifyEnvelope
  rw [Admission.prepareCall_eq bits abi auth items dataPresent live]
  cases prepared : admitEnvelope (fun e => auth (.ofEnvelope e)) items with
  | none => rfl
  | some pair =>
    obtain ⟨e, ctx⟩ := pair
    have agree := passes e ctx prepared
    obtain ⟨same, cap⟩ := admitted prepared
    subst items
    let n := witnessSize e.items
    let budget := (571 : UInt32) + n.toUInt32
    have exactWork : budget.toNat = 571 + n := by
      change (((571 : UInt32) + UInt32.ofNat n).toNat = _)
      have bound : n < 4294967296 := Nat.lt_of_le_of_lt cap (by decide)
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' bound]
      change (571 + n) % 4294967296 = 571 + n
      apply Nat.mod_eq_of_lt
      dsimp [n]
      omega
    have room := Nat.le_trans e.program_le_size cap
    have ⟨stream, program⟩ := item_views e
    change walked walks ctx (e.items[1]?.getD []) (scratch.start (e.items[0]?.getD []) budget) =
      Receipt.ofLeaf (571 + n) (Execute.evalLeaf ctx e.program e.stream (571 + n))
    rw [program, stream, walked, agree.scan, Execute.evalLeaf_eq _ _ _ _ room]
    unfold VM.evalLeaf
    cases parsed : Wire.scan e.program with
    | malformed => rfl
    | success => exact congrArg (fun balance => Receipt.mk true 0 balance) exactWork
    | program code =>
      let m := Resident.initial e.stream budget scratch.lengths scratch.order scratch.payload scratch.digests
      have eq := agree.execute code parsed
      change Option.Rel (fun t logical => t.Valid ctx budget ∧ t.view = logical)
        (walks.execute ctx e.program m) (execCode ctx (.start e.program code) code m.view) at eq
      change (match walks.execute ctx e.program m with
        | some t => if t.store.mainCount = 0 ∧ t.store.altCount = 0 ∧ t.cursor = t.input.length
                    then publish t else reject
        | none => reject) = _
      rw [← exactWork]
      change _ = Receipt.ofLeaf budget.toNat ((execCode ctx (.start e.program code) code m.view).bind VM.finish)
      cases out : walks.execute ctx e.program m <;> rw [out] at eq
      · cases rhs : execCode ctx (.start e.program code) code m.view <;> rw [rhs] at eq
        · rfl
        · cases eq
      · cases rhs : execCode ctx (.start e.program code) code m.view <;> rw [rhs] at eq
        · cases eq
        · cases eq with
          | some rel => rw [← rel.2]; exact normal_exit rel.1

/-- The C authentication interface receives the original control and
tagged annex bytes. The transaction authenticator does not read the stream. -/
def transactionAuth (tx : Tx) (idx : UInt32) (a : Admission.Args) : Option Context :=
  authenticate tx idx ⟨[], a.program, a.control.drop 1, a.annex.tail?⟩

private theorem transactionAuth_eq (tx : Tx) (idx : UInt32) (e : Envelope) :
    transactionAuth tx idx (.ofEnvelope e) = authenticate tx idx e := by
  rcases e with ⟨s, p, path, _ | ann⟩ <;> rfl

theorem checkInput_eq (walks : Walks) (scratch : Scratch)
    (bits : Nat) (abi : bits = 32 ∨ bits = 64) (dataPresent : Bytes → Bool)
    (tx : Tx) (idx : UInt32) (items : List Bytes)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true)
    (passes : ∀ e ctx, admitEnvelope (authenticate tx idx) items = some (e, ctx) →
      Agrees walks scratch ctx e ((571 : UInt32) + (witnessSize items).toUInt32)) :
    run walks scratch bits dataPresent (transactionAuth tx idx) items true =
      Receipt.ofLeaf (571 + witnessSize items) (Host.checkInput tx idx items) := by
  have authEq : (fun e => transactionAuth tx idx (.ofEnvelope e)) = authenticate tx idx :=
    funext (transactionAuth_eq tx idx)
  rw [run_eq walks scratch bits abi dataPresent _ items live (by rwa [authEq]), authEq, verifyEnvelope_eq]

/-- Failure to finish the physical workspace suppresses publication even
after both passes agree and execution accepts. -/
theorem failed_finish (walks : Walks) (scratch : Scratch) (bits : Nat) (dataPresent : Bytes → Bool)
    (auth : Admission.Args → Option Context) (items : List Bytes) :
    run walks scratch bits dataPresent auth items false = ⟨false, 0, 0⟩ := by
  unfold run
  cases Admission.prepareCall bits dataPresent auth items with
  | none => rfl
  | some pair => rfl

end RegScript.CSource.Verify
