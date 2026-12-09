import RegScript.CSourceMixedWalk
import RegScript.CSourceVerifiedPasses

namespace RegScript.CSource.MixedReceipt
open VM Native Wire CellWrite MixedExec

/-- Inactive slots and the workspace's existing payload may contain
arbitrary data before rs_verify clears the named register lengths. -/
structure Resources (σ : Type) where
  providers : Providers σ
  abi : Charge.SizeABI
  layout : Layout
  memory : Memory σ
  order : Nat → UInt16
  digests : Fin 7 → Sighash.Digest
  scratch : Driver.Scratch
  host : Context → Sighash.HostDigest

/-- The resident layout reads every active value from its cell buffer. -/
private def Resources.decoder (_ : Resources σ) : Decoder σ :=
  fun _ _ n => List.replicate n 0

private def env (r : Resources σ) (ctx : Context) (program stream : Bytes) : Env σ :=
  ⟨r.providers, r.decoder, by simp [Operand.Sized, Resources.decoder], fun _ _ _ => none, r.abi, r.layout, program, stream, r.host ctx, ctx, {}⟩

private def cells (r : Resources σ) : Dest.State σ :=
  ⟨{r.memory with length := fun i => if i < 15 then 0 else r.memory.length i},
   0, 65535, 0, 0, r.order⟩

private def window (b : Bytes) : Reader := ⟨⟨some 0, b.length⟩, 0⟩

private def initial (r : Resources σ) (program stream : Bytes) (budget : UInt32) : MixedExec.State σ :=
  ⟨⟨{window program with pos := (Driver.startWalk program r.scratch).position.toNat},
    window stream, cells r⟩, ⟨0, budget⟩, ⟨0xffffffff, 0, r.digests⟩⟩

private theorem observe_initial (r : Resources σ) :
    let store := Dest.observe r.decoder r.layout (cells r)
    store = Store.initial store.cells.lengthAt store.order store.value := by
  dsimp only
  unfold Dest.observe cells Store.initial
  congr 1
  funext reg
  simp [slotValue, reg.isLt, readBytes]

private theorem window_live (b : Bytes) (max : Nat) (bounded : b.length ≤ max) :
    (window b).Live b max := ⟨by simp [window], bounded, by simp [window], by simp [window]⟩

private theorem start_ok (r : Resources σ) (ctx : Context) (program stream : Bytes) (budget : UInt32)
    (res : Dest.Resident r.layout r.memory) (codeSize : program.length ≤ 4000000)
    (streamSize : stream.length ≤ 4000000) :
    Valid (env r ctx program stream) (initial r program stream budget) 4000000 budget.toNat := by
  have owned := observe_initial r
  have inv : (Dest.observe r.decoder r.layout (cells r)).Valid [] := by
    rw [owned]; exact Store.initial_valid ..
  refine ⟨window_live program _ codeSize, window_live stream _ streamSize, ⟨[], inv⟩,
    ⟨res.width, res.slots, res.backing⟩, Nat.zero_add _, DigestCache.empty_agrees 0xffffffff (fun i => (r.digests i).val) ctx⟩

private theorem start_view (r : Resources σ) (ctx : Context) (program stream : Bytes) (budget : UInt32) :
    view (env r ctx program stream) (initial r program stream budget) =
      ({ stream, work := budget.toNat } : Machine) := by
  simp only [view, BaseExec.machine, initial, env]
  rw [observe_initial]
  simp [Store.initial, Store.view, Store.mainIds, Store.altIds, Reader.unread, window]

/-- The original witness span and its absolute cursor are retained in the
native observation. The register/stack payload, cache and both counter
words are read from the physical machine after execution. -/
private def native (e : Env σ) (s : MixedExec.State σ) : Resident :=
  ⟨Dest.observe e.d e.layout s.cells, (e.witness.drop (s.stream.data.getD 0)).take s.stream.len,
   s.stream.pos, s.work.spent.toNat, s.work.remaining.toNat, s.cache.view, e.vm.curve⟩

private theorem native_valid (e : Env σ) (s : MixedExec.State σ) {max : Nat} (budget : UInt32)
    (h : Valid e s max budget.toNat) : (native e s).Valid e.ctx budget := by
  obtain ⟨_, stream, owned, _, exactWork, digests⟩ := h
  have capacity := stream.backing
  have pos := stream.cursor
  refine ⟨owned, ?_, exactWork, digests⟩
  simp only [native, List.length_take, List.length_drop]
  omega

private theorem native_view (e : Env σ) (s : MixedExec.State σ) :
    (native e s).view = view e s := by
  simp [native, Resident.view, view, BaseExec.machine, Store.view, Reader.unread,
    List.drop_take, List.drop_drop]

/-- Run the same caller on byte length plus one transitions. A successful
READ or SIGHASH always consumes two bytes, regardless of its destination. -/
def execute (r : Resources σ) (ctx : Context) (program : Bytes) (m : Resident) : Option Resident :=
  let e := env r ctx program m.input
  (MixedExec.execute e r.scratch (program.length+1) (initial r program m.input m.remaining.toUInt32)).map
    (native e)

private theorem wire_size (ops : List Instruction) : (wire ops).length = 2 * ops.length := by
  induction ops <;> simp_all [wire]; omega

private theorem scan_range (ops : List Instruction) (fuel off : Nat) (room : ops.length ≤ fuel) :
    scanRange fuel off 0 0 (wire ops) [] = .program (code off ops) := by
  induction ops generalizing fuel off with
  | nil => cases fuel <;> rfl
  | cons op ops ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have frameEq : frame op.header (op.operand :: wire ops) = some (.op [op.operand] (wire ops)) := by
        rcases op.family with f | f <;> simp [frame, f, fixed, span]
      simp only [wire, code, scanRange, frameEq]
      exact (scanRange_cons_program_iff ..).2 ⟨_, ih fuel (off+2) (by simpa using room), rfl⟩

theorem scan_program (ops : List Instruction) : scan (wire ops) = .program (code 0 ops) :=
  scan_range ops _ _ (by rw [wire_size]; omega)

/-- Discharges the complete execution obligation of the public C verifier
for every mixed program in this family and every admitted witness size.
The observations on both sides include all remaining work and all VM data. -/
theorem execute_eq (r : Resources σ) (ctx : Context) (ops : List Instruction)
    (stream : Bytes) (budget : UInt32) (scratch : Verify.Scratch)
    (res : Dest.Resident r.layout r.memory) (programSize : (wire ops).length ≤ 4000000)
    (streamSize : stream.length ≤ 4000000)
    (faithful : ∀ site flag, (r.host ctx site flag).map Subtype.val = ctx.sighash site.toNat flag)
    (parsed : List Instr) (scanOK : scan (wire ops) = .program parsed) :
    let initial := Verify.clearRegisters (scratch.start stream budget)
    Option.Rel (fun t logical => t.Valid ctx budget ∧ t.view = logical)
      (execute r ctx (wire ops) initial)
      (execCode ctx (.start (wire ops) parsed) parsed initial.view) := by
  rw [scan_program] at scanOK
  cases scanOK
  rw [Verify.clear_start]
  let e := env r ctx (wire ops) stream
  let s := initial r (wire ops) stream budget
  have room : ops.length < (wire ops).length + 1 := by rw [wire_size]; omega
  obtain ⟨out, _, ran, rel⟩ := run_program e r.scratch ops s (.start (wire ops) (code 0 ops)) 0 room
    (start_ok r ctx _ stream budget res programSize streamSize) (by decide) budget.toNat_lt
    (by change ((wire ops).drop 0).take ((wire ops).length-0) = _; simp) faithful
  change Option.Rel _ (Option.map (native e) (MixedExec.execute e r.scratch _ _)) _
  have workEq : budget.toNat.toUInt32 = budget := by simp
  simp only [Resident.initial, workEq]
  change Option.Rel _ ((MixedExec.execute e r.scratch ((wire ops).length + 1) s).map (native e))
    (execCode ctx _ (code 0 ops) ({stream, work := budget.toNat} : Machine))
  rw [ran]
  have atStart : view e s = ({stream, work := budget.toNat} : Machine) := start_view ..
  rw [atStart] at rel
  change Option.Rel _ _ (execCode ctx _ _ _) at rel
  cases out with
  | none =>
    cases h : execCode ctx (.start (wire ops) (code 0 ops)) (code 0 ops) {stream, work := budget.toNat} <;>
      rw [h] at rel
    · exact .none
    · cases rel
  | some pair =>
    rcases pair with ⟨tag, final⟩
    cases h : execCode ctx (.start (wire ops) (code 0 ops)) (code 0 ops) {stream, work := budget.toNat} <;>
      rw [h] at rel
    · cases rel
    · cases rel with
      | some same => exact .some ⟨native_valid e final budget same.2.1, (native_view ..).trans same.2.2⟩

private theorem items_program (e : Envelope) : e.items[1]? = some e.program := by
  cases e.payload <;> simp [Envelope.items, Host.leafWitness, *]

private theorem stream_le_size (e : Envelope) : e.stream.length ≤ Host.witnessSize e.items := by
  rcases e with ⟨_,_,_, _ | _⟩ <;> simp [Envelope.items, Host.leafWitness, Host.witnessSize] <;> omega

/-- Equality of the public return bit, spent and remaining work on every
transaction witness with this raw program. It covers failed admission,
all control path depths, host rejection, cache hits, dirty stacks and
unread witness bytes. The callback must implement the installed context
only after authentication succeeds. -/
theorem checkInput_eq (r : Resources σ) (scratch : Verify.Scratch) (ops : List Instruction)
    (tx : Host.Tx) (idx : UInt32) (items : List Bytes) (program : items[1]? = some (wire ops))
    (bits : Nat) (abi : bits = 32 ∨ bits = 64) (dataPresent : Bytes → Bool)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true) (resident : Dest.Resident r.layout r.memory)
    (faithful : ∀ e ctx, admitEnvelope (authenticate tx idx) items = some (e, ctx) →
      ∀ site flag, (r.host ctx site flag).map Subtype.val = ctx.sighash site.toNat flag) :
    Verify.run (VerifiedPasses.walks r.scratch (execute r)) scratch bits dataPresent
        (Verify.transactionAuth tx idx) items true =
      Receipt.ofLeaf (571 + Host.witnessSize items) (Host.checkInput tx idx items) := by
  apply VerifiedPasses.checkInput_eq _ _ _ _ abi _ _ _ _ live
  intro e ctx admitted
  obtain ⟨same, cap⟩ := Verify.admitted admitted
  have eq := same ▸ program
  rw [items_program e] at eq
  have encoded := Option.some.inj eq
  rw [same] at cap
  have pSize := Nat.le_trans e.program_le_size cap
  have sSize := Nat.le_trans (stream_le_size e) cap
  intro parsed scanOK
  rw [encoded] at pSize scanOK ⊢
  exact execute_eq r ctx ops e.stream _ scratch resident pSize sSize (faithful _ _ admitted) parsed scanOK

/-- The verifier callback returning the installed transaction digest in a
32-byte output buffer. A declined request returns no digest. -/
def digest (ctx : Context) (site : UInt32) (flag : UInt8) : Option Sighash.Digest := do
  let bs ← ctx.sighash site.toNat flag
  if h : bs.length = 32 then return ⟨bs, h⟩ else none

private theorem digest_size {tx : Host.Tx} {idx : UInt32} {e : Envelope} {items : List Bytes}
    {ctx : Context} (admitted : admitEnvelope (authenticate tx idx) items = some (e, ctx))
    {site : UInt32} {flag : UInt8} {bs : Bytes} (got : ctx.sighash site.toNat flag = some bs) :
    bs.length = 32 := by
  simp only [admitEnvelope, bind, pure, Option.bind_eq_some_iff] at admitted
  obtain ⟨_, _, en, _, _, _, c, auth, eq⟩ := admitted
  cases Option.some.inj eq
  simp only [authenticate, bind, pure, Option.bind_eq_some_iff] at auth
  obtain ⟨input, _, _, _, context⟩ := auth
  cases Option.some.inj context
  change Host.sighash Hash.sha256 tx idx _ _ site.toNat flag = some bs at got
  unfold Host.sighash at got
  simp only [bind, pure, Option.bind_eq_some_iff] at got
  obtain ⟨_, _, _, _, result⟩ := got
  split at result <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at result
  all_goals
    obtain ⟨_, _, rfl⟩ := result
    exact Hash.sha256_length _

/-- Install the actual authenticated BIP 341 digest function. The complete
public receipt equality then has no assumption about a digest provider. -/
theorem transaction_eq (resources : Resources σ) (scratch : Verify.Scratch) (ops : List Instruction)
    (tx : Host.Tx) (idx : UInt32) (items : List Bytes) (program : items[1]? = some (wire ops))
    (bits : Nat) (abi : bits = 32 ∨ bits = 64) (dataPresent : Bytes → Bool)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true)
    (resident : Dest.Resident resources.layout resources.memory) :
    let r := {resources with host := digest, abi := if bits = 32 then .word32 else .word64}
    Verify.run (VerifiedPasses.walks r.scratch (execute r)) scratch bits dataPresent
        (Verify.transactionAuth tx idx) items true =
      Receipt.ofLeaf (571 + Host.witnessSize items) (Host.checkInput tx idx items) := by
  intro r
  apply checkInput_eq r scratch ops tx idx items program bits abi dataPresent live resident
  intro e ctx ok site flag
  change (digest ctx site flag).map Subtype.val = _
  cases h : ctx.sighash site.toNat flag with
  | none => simp [digest, h]
  | some v => simp [digest, h, digest_size ok h]

/-- A raw witness is covered when any decoded program it can submit for
execution consists of READ and SIGHASH. Malformed envelopes, malformed
bytecode and success markers need no execution handlers. -/
def Covered (items : List Bytes) : Prop :=
  ∀ e, envelope items = some e → ∀ code, scan e.program = .program code →
    ∃ ops, e.program = wire ops

/-- Equality as functions on raw witnesses in the proved domain. One
source verifier handles the entire domain. Only the proof selects an
instruction sequence when a witness actually reaches execution. -/
theorem verifier_eq (resources : Resources σ) (scratch : Verify.Scratch)
    (bits : Nat) (abi : bits = 32 ∨ bits = 64)
    (resident : Dest.Resident resources.layout resources.memory) :
    (fun tx idx (w : Subtype Covered) =>
      let r := {resources with host := digest, abi := if bits = 32 then .word32 else .word64}
      Verify.run (VerifiedPasses.walks r.scratch (execute r)) scratch bits (fun _ => true)
        (Verify.transactionAuth tx idx) w.val true) =
    (fun tx idx (w : Subtype Covered) =>
      Receipt.ofLeaf (571 + Host.witnessSize w.val) (Host.checkInput tx idx w.val)) := by
  funext tx idx w
  by_cases found : ∃ ops, w.val[1]? = some (wire ops)
  · obtain ⟨ops, raw⟩ := found
    exact transaction_eq resources scratch ops tx idx w.val raw bits abi _ (by simp) resident
  · apply VerifiedPasses.terminal_checkInput_eq _ _ _ _ abi _ _ _ _ (by simp)
    intro e ctx admitted code parsed
    have items := (Verify.admitted admitted).1
    obtain ⟨ops, raw⟩ := w.property e (envelope_eq_some.mpr items) code parsed
    exact found ⟨ops, items ▸ (items_program e).trans (congrArg some raw)⟩

end RegScript.CSource.MixedReceipt
