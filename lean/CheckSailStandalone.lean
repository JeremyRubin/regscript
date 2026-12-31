import CheckSailRelease
import RegScript.CSource.Public.Code
import InputServiceInput
import InputReserveInvalid
import InputExecution
import InputCaller
import InputReceiptBytes

/-! Standalone rs_verify reserves the budget from the authenticated
  program itself. Relate this path to the same interpreter and receipt
  as pooled verification, including rejected and zero-budget headers. -/
namespace RegScript.RV64.SailProof.Standalone

open Verifier WalkBatch.Preflight Input.Reservation

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {r w : Registers}
  {base pc slots width src owner : Nat} {refs : Input.Pointers} {items : List (List UInt8)}
  {e : PooledEntry.Input} {ticks : UInt32} {ctx : Extensions.TxGet.Context}
  {host : ReleaseMachine.Host} {ok : Bool}

theorem sourceBudget (e : PooledEntry.Input) :
    budget e.physical e.decoded = CSource.ReleasePublic.budget e := by
  unfold budget reserveUnits RVReserve.amount CSource.ReleasePublic.budget
  cases Compute.readHeader (e.decoded.map UInt8.toFin) with
  | none => rfl
  | some pair =>
    obtain ⟨header, tail⟩ := pair
    by_cases small : header.declared.getD (164+e.physical) ≤ 4000000 <;>
      simp [Compute.blockLimit, guard, failure, small]

private theorem admitted (valid : e.admissible 0 = true)
    (price : budget e.physical e.decoded = some ticks) : e.admissible ticks = true := by
  unfold budget at price
  obtain ⟨n, cost, rfl⟩ := Option.map_eq_some_iff.mp price
  have := reserveUnits.bound cost
  simp only [PooledEntry.Input.admissible, Bool.and_eq_true, decide_eq_true_eq] at valid ⊢
  refine ⟨⟨valid.1.1, ?_⟩, valid.2⟩
  change (4*n).toUInt32.toNat ≤ 4*4000000
  rw [UInt32.toNat_ofNat_of_lt' (show 4*n < 2^32 by omega)]
  omega

def result (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (e : PooledEntry.Input) (ok : Bool) :
    Option PooledEntry.Receipt := do
  guard ok
  let ticks ← budget e.physical e.decoded
  let entry ← PooledEntry.atEntry e.decoded.length ticks
  let st ← Extensions.run ctx host e.decoded e.stream entry.remaining.toNat
  return ReleaseInterpreter.bodyReceipt entry st

theorem source (auth : CSource.ReleasePublic.Auth) (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (packed : CSource.ReleasePublic.unpack items none = some e)
    (valid : e.admissible 0 = true) :
    let expected := result ctx host e (auth e.decoded e.control e.annex)
    CSource.ReleasePublic.standalone CSource.ReleasePublic.rawBudget (Extensions.run ctx)
      host auth true items = (expected.getD {}, expected.isSome) := by
  rw [show CSource.ReleasePublic.rawBudget = CSource.ReleasePublic.budget from
    funext CSource.ReleasePublic.rawBudget_eq]
  unfold CSource.ReleasePublic.standalone result
  simp only [packed, valid, ← sourceBudget]
  cases auth e.decoded e.control e.annex with
  | false => rfl
  | true =>
    cases price : budget e.physical e.decoded with
    | none => rfl
    | some ticks =>
      have good := admitted valid price
      simp [PooledEntry.pooled, PooledEntry.verifyInput, good, guard, ReleaseInterpreter.bodyServices]
      cases PooledEntry.atEntry e.decoded.length ticks with
      | none => exact ⟨rfl,rfl⟩
      | some entry =>
        simp only [Option.bind_some]
        cases Extensions.run ctx host e.decoded e.stream entry.remaining.toNat <;> exact ⟨rfl,rfl⟩

private theorem direct (packed : CSource.ReleasePublic.unpack items none = some e) :
    e.transmittedLength = e.decoded.length := by
  unfold CSource.ReleasePublic.unpack at packed
  split at packed <;> cases packed <;> rfl

private theorem within (sent : e.transmittedLength = e.decoded.length) :
    e.decoded.length ≤ e.physical := by
  have size := Input.itemSize.bounds e.decoded.length
  change e.decoded.length ≤
    Input.physical e.stream.length e.transmittedLength e.control.length e.annex
  rw [sent, Input.physical]
  omega

def Observation (domain : Nat → Prop) (r : Registers) (answer : Option PooledEntry.Receipt)
    (cpu : Cpu) :=
  ∃ t a, Ready cpu t (BitVec.ofNat 64 (r 1)) ∧ Preserved r t ∧
    t 10 = answer.isSome.toNat ∧ Covers cpu a domain ∧
    (r 14 ≠ 0 → readReceipt a (r 14) = answer.getD {})

private theorem observe {answer : Option PooledEntry.Receipt}
    (post : Answer domain s r m base answer.isSome)
    (body : ∀ receipt, answer = some receipt → readReceipt m (base+96) = receipt) :
    ∃ cpu fuel, Link.Runs text fuel s cpu ∧ Observation domain r answer cpu := by
  obtain ⟨fuel, cpu, t, a, run, ready, held, bit, ram, failed, words⟩ := post
  refine ⟨cpu, fuel, run, t, a, ready, held, bit, ram, ?_⟩
  intro present
  unfold readReceipt
  cases answer with
  | none =>
    have zero : ∀ i ∈ [0,4,8,12,16], readLE a 4 (r 14 + i) = 0 :=
      (failed rfl).words present
    have first := zero 0 (by decide)
    rw [Nat.add_zero] at first
    rw [first, zero 4 (by decide), zero 8 (by decide),
      zero 12 (by decide), zero 16 (by decide)]
    rfl
  | some receipt =>
    have copy := words present rfl
    have first := copy 0 (by decide)
    rw [Nat.add_zero, Nat.add_zero] at first
    rw [first, copy 4 (by decide), copy 8 (by decide), copy 12 (by decide), copy 16 (by decide)]
    exact body receipt rfl

/-- The witness array contains three descriptors, plus an optional annex.
    All pointed-to spans are described after the public entry clears the
    receipt and workspace status. -/
structure ABI (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
    (base pc slots width : Nat) (refs : Input.Pointers) (e : PooledEntry.Input) : Prop where
  ready : Ready s r (ptr 0)
  ram : Covers s m domain
  bounds : Input.DirectBounds domain base pc r
  witness : Input.DirectWitness domain base r (initial m (standaloneArgs r)) refs
    e.stream.length e.decoded.length e.control e.annex
  program : Input.AuthSpan domain base refs.wire e.decoded.length e.decoded
    (initial m (standaloneArgs r))
  outside : Libc.External refs.callback
  safe : ReceiptSafe base r
  layout : e.admissible 0 = true →
    Input.Layout domain base (r 11) (r 10) refs.wire slots width e.decoded dataAddress rodata
    (initial m (standaloneArgs r))
  stream : Input.StreamSource domain base (initial m (standaloneArgs r)) (r 12) refs.stream e.stream
  away : e.stream.length ≠ 0 → Input.OutsideInput base refs.stream e.stream.length
  streamRoom : refs.stream + e.stream.length < 2^64
  streamWork : e.stream.length ≠ 0 →
    AwayFromWorkspace (r 10) slots width refs.stream e.stream.length
  below : e.admissible 0 = true → 0x1bbc0 ≤ base - 22576 - execStackDepth
  workSafe : Input.OutsideOutput (standaloneArgs r) (r 10) (workspaceSize slots width)

def Started (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
    (base pc slots width : Nat) (refs : Input.Pointers) (e : PooledEntry.Input) (ok : Bool) :=
  (∀ ctx host, result ctx host e ok = none) ∧ (∃ a, Answer domain s r a base false) ∨
    ok = true ∧ ∃ ticks fuel t a, budget e.physical e.decoded = some ticks ∧
      Compute.entry e.decoded.length ≤ ticks.toNat ∧
      Entry domain s r t a base pc (r 10) refs.wire slots width refs.stream (r 11)
        fuel e.stream e.decoded ticks ∧
      Input.ZeroReceipt (standaloneArgs r) a ∧ Input.workspaceOK a (r 10) = true ∧
      (∀ k, (k < base-160 ∨ base+464 ≤ k) → a k = initial m (standaloneArgs r) k)

private theorem initialized
    (abi : ABI domain s r m base pc slots width refs e) (valid : e.admissible 0 = true)
    (same : ∀ k, (k < base-160 ∨ base+464 ≤ k) → a k = initial m (standaloneArgs r) k) :
    Input.ZeroReceipt (standaloneArgs r) a ∧ Input.workspaceOK a (r 10) = true := by
  refine ⟨abi.safe.keep (Input.initial_output _ _) same, ?_⟩
  have gap := (abi.layout valid).gap
  have := (abi.layout valid).headerSize
  unfold Input.OutsideInput at gap
  have live : standaloneArgs r 10 ≠ 0 := abi.witness.args.workspace
  have status : readLE a 4 (r 10+3068) = 0 := by
    rw [read_same _ _ (fun k lo hi => same k (by omega))]
    change readLE (initial m (standaloneArgs r)) 4 (standaloneArgs r 10+3068) = 0
    rw [initial, resetWorkspace, if_neg live]
    exact read_store _ _ _ _ (by decide)
  rw [Input.workspaceOK, status]
  rfl

/-- Bind the bytes seen by authentication to the same descriptor used
    to read the header. All four ways to stop before the deque entry
    return a zero receipt, including a well-formed but short budget. -/
theorem ABI.start (abi : ABI domain s r m base pc slots width refs e)
    (sent : e.transmittedLength = e.decoded.length) (valid : e.admissible 0 = true) :
    ∃ w a, CallbackData domain base refs.wire w a e ∧
      Input.ThroughAuth text domain s a w inputBase refs.callback refs.user refs.wire
        e.decoded.length (fun ok back => Link.ThroughFills text domain
          (fun cpu => Started domain cpu r m base pc slots width refs e ok) back) := by
  have shape := valid
  simp only [PooledEntry.Input.admissible, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at shape
  obtain ⟨⟨⟨⟨⟨⟨⟨small, _⟩, annex⟩, len⟩, size⟩, head⟩, _⟩, _⟩ := shape
  change e.physical ≤ 4000000 at small
  obtain ⟨w, a, same, stack, spans, saved, price, pool, output, work, service, items,
    n, u, hit, request, resume⟩ := standalone_authenticate abi.ready abi.ram abi.bounds
      abi.witness abi.program sent small annex len size head abi.outside.afterText
  refine ⟨w, a, spans, n, u, hit, request, ?_⟩
  intro ok back v ready ram kept bit
  obtain ⟨t, ret⟩ := resume ok back v ready ram kept bit
  have clear := (initialized (a := a) abi valid (fun k away => same k (by omega))).1
  cases ok with
  | false =>
    exact .done (.inl ⟨fun _ _ => rfl,
      ⟨a, (denied ret stack).answer abi.bounds abi.safe clear⟩⟩)
  | true =>
    have path := authenticated ret stack saved pool output abi.bounds
      (by rw [work, service]; exact (abi.layout valid).keep same) (items.symm ▸ abi.stream.keep same) abi.away
      (price.symm ▸ small) (price.symm ▸ within sent)
    rw [work, service, price] at path
    apply path.map
    intro cpu step
    cases h : budget e.physical e.decoded with
    | none =>
      rw [h] at step
      exact .inl ⟨fun _ _ => by simp [result, h, guard],
        ⟨a, step.answer abi.bounds abi.safe clear⟩⟩
    | some ticks =>
      rw [h] at step
      dsimp only at step
      unfold Input.Reservation.Entered at step
      split at step
      · rename_i enough
        obtain ⟨fuel, w, z, entry, preserved⟩ := step
        have outside (k : Nat) (away : k < base-160 ∨ base+464 ≤ k) :=
          (preserved k away).trans (same k (by omega))
        obtain ⟨blank, status⟩ := initialized abi valid outside
        exact .inr ⟨rfl, ticks, fuel, w, z, h, enough, entry, blank, status, outside⟩
      rename_i short
      have no : PooledEntry.atEntry e.decoded.length ticks = none := by
        rw [PooledEntry.atEntry_eq, if_neg short]
      exact .inl ⟨fun _ _ => by simp [result, h, guard, no],
        ⟨a, step.answer abi.bounds abi.safe clear⟩⟩

def charged (n : Nat) (ticks : UInt32) : PooledEntry.Receipt :=
  let work := Input.entryWork n ticks
  { spent := work.spent, remaining := work.remaining }

private theorem paid (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (price : budget e.physical e.decoded = some ticks)
    (enough : Compute.entry e.decoded.length ≤ ticks.toNat) :
    let entry := charged e.decoded.length ticks
    result ctx host e true = (Extensions.run ctx host e.decoded e.stream entry.remaining.toNat).map
      (ReleaseInterpreter.bodyReceipt entry) := by
  have debit : PooledEntry.atEntry e.decoded.length ticks = some (charged e.decoded.length ticks) := by
    rw [PooledEntry.atEntry_eq, if_pos enough]
    rfl
  simp [result, price, debit, guard]
  cases Extensions.run ctx host e.decoded e.stream
    (charged e.decoded.length ticks).remaining.toNat <;> rfl

private theorem drive {svc : Option Link.Services}
    (abi : ABI domain s r m base pc slots width refs e)
    (sent : e.transmittedLength = e.decoded.length) (valid : e.admissible 0 = true)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (ok : Bool)
    (resume : ok = true →
      ∀ cpu ticks fuel t a, budget e.physical e.decoded = some ticks →
        Compute.entry e.decoded.length ≤ ticks.toNat →
        Entry domain cpu r t a base pc (r 10) refs.wire slots width refs.stream (r 11)
          fuel e.stream e.decoded ticks →
        Input.ZeroReceipt (standaloneArgs r) a → Input.workspaceOK a (r 10) = true →
        (∀ k, (k < base-160 ∨ base+464 ≤ k) → a k = initial m (standaloneArgs r) k) →
        Input.Delivers domain refs.callback ok owner svc cpu
          (Observation domain r (result ctx host e ok))) :
    Input.Delivers domain refs.callback ok owner svc s (Observation domain r (result ctx host e ok)) := by
  obtain ⟨_, _, _, request⟩ := abi.start sent valid
  apply Input.Delivers.auth request
  intro back fills
  apply Input.Delivers.fills fills
  rintro cpu (⟨failed, a, rejected⟩ | ⟨approved, ticks, fuel, t, a, price, enough, rest⟩)
  · rw [failed ctx host]
    obtain ⟨state, _, steps, data⟩ := observe (answer := none) rejected (by simp)
    exact ⟨state, .done (Libc.lift steps), data⟩
  exact resume approved cpu ticks fuel t a price enough rest.1 rest.2.1 rest.2.2.1 rest.2.2.2

private theorem rejectInvalid {svc : Option Link.Services}
    (abi : ABI domain s r m base pc slots width refs e)
    (sent : e.transmittedLength = e.decoded.length) (bad : e.admissible 0 = false) :
    Input.Delivers domain refs.callback ok owner svc s (Observation domain r none) := by
  have fail := Input.Reservation.invalid abi.bounds abi.ready abi.ram abi.witness
  have rejected : Rejected domain s r (initial m (standaloneArgs r)) base pc := by
    apply fail
    rintro ⟨small, annex, len, size, head⟩
    rw [← sent] at small
    change e.physical ≤ 4000000 at small
    have good : e.admissible 0 = true := by
      have := within sent
      simp only [PooledEntry.Input.admissible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨small, Nat.le_trans this small⟩, annex⟩, len⟩, size⟩, head⟩,
        by decide⟩, by change e.decoded.length ≤ 16 * e.physical; omega⟩
    exact Bool.false_ne_true (bad.symm.trans good)
  have answer := rejected.answer abi.bounds abi.safe (Input.initial_output _ _)
  obtain ⟨cpu, _, steps, data⟩ := observe (answer := none) answer (by simp)
  exact ⟨cpu, .done (Libc.lift steps), data⟩

private theorem afterDeque {start : Cpu} {fuel addr size : Nat} {svc : Option Link.Services}
    {body : Option ReleaseMachine.State}
    (abi : ABI domain s r m base pc slots width refs e)
    (entry : Entry domain start r w a base pc (r 10) refs.wire slots width refs.stream (r 11)
      fuel e.stream e.decoded ticks)
    (blank : Input.ZeroReceipt (standaloneArgs r) a) (status : Input.workspaceOK a (r 10) = true)
    (space : Input.Separate base (r 10) width addr size)
    (output : size = 0 ∨
      Input.OutsideOutput (standaloneArgs r) (bankBase (r 10) width addr) size)
    (kept : CallerBytes (dequeView w) (r 10) width addr size a z)
    {cpu : Cpu}
    (deque : CallerResult text domain cpu w (inputBase+209) z body.isSome)
    (words : ∀ st, body = some st →
      ResultWords (dequeView w) a (Input.entryWork e.decoded.length ticks) st z) :
    let initial := charged e.decoded.length ticks
    Input.Delivers domain refs.callback ok owner svc cpu
      (Observation domain r (body.map (ReleaseInterpreter.bodyReceipt initial))) := by
  have saved := space.caller entry.fixed.sp entry.machine kept
  have clear := blank.execution entry.fixed.sp entry.machine space.room abi.safe
    abi.workSafe.cells output kept
  obtain ⟨ptr, resident, valid⟩ := saved.finish entry.workspace entry.layout.resident
  have caller := entry.caller.keep (a := z) (fun k lo hi => saved.stack k (by omega) (by omega) (by omega))
  have dest : readLE z 8 (base+16) = r 14 :=
    (read_same _ _ (fun k lo hi => saved.stack k (by omega) (by omega) (by omega))).trans entry.receipt
  obtain ⟨_, _, held, verdict, hit⟩ := deque
  have post := finish hit (entry.fixed.preserved held) verdict caller abi.bounds ptr resident dest abi.safe clear
  rw [valid, status, Bool.true_and] at post
  let first := charged e.decoded.length ticks
  let answer := body.map (ReleaseInterpreter.bodyReceipt first)
  have checked : Answer domain cpu r z base answer.isSome := by
    simpa only [answer, Option.isSome_map] using post
  have copied (receipt : PooledEntry.Receipt) (result : answer = some receipt) :
      readReceipt z (base+96) = receipt := by
    obtain ⟨st, eq, rfl⟩ := Option.map_eq_some_iff.mp result
    have data := release_receipt (v := dequeView w) first entry.dispatches entry.calls entry.blocks
      (words st eq)
    change readReceipt z (w 10+16) = _ at data
    rw [entry.machine] at data
    exact data
  obtain ⟨back, _, steps, observed⟩ := observe checked copied
  exact ⟨back, .done (Libc.lift steps), observed⟩

def Storage (ports : Option ServicePCs) (svc : Option Link.Services) (domain : Nat → Prop) (r : Registers)
    (base slots width owner : Nat) (refs : Input.Pointers) (e : PooledEntry.Input)
    (dir : ReleaseControl.Directory) :=
  ∀ zero, backing dir slots width = .allocate zero →
    Input.Storage domain (standaloneArgs r) base (r 10) slots width refs.wire
      e.decoded.length owner (storageBytes dir) ∧
    BorrowedInputs ports svc (r 11) refs.stream e.stream.length (storageBytes dir) owner

private theorem allocated {ports : Option ServicePCs} {start cpu : Cpu} {fuel : Nat} {svc : Option Link.Services}
    {body : Option ReleaseMachine.State} {dir : ReleaseControl.Directory}
    (abi : ABI domain s r m base pc slots width refs e)
    (entry : Entry domain start r w a base pc (r 10) refs.wire slots width refs.stream (r 11)
      fuel e.stream e.decoded ticks)
    (blank : Input.ZeroReceipt (standaloneArgs r) a) (status : Input.workspaceOK a (r 10) = true)
    (separate : Input.Separate base (r 10) width 0 0)
    (available : Storage ports svc domain r base slots width owner refs e dir)
    (table : readLE (clearLengths z (r 10)) 8 (w 10+8) = r 11)
    (path : ResultPaths svc text domain cpu (dequeView w) w (inputBase+209) z routineScanSite
      (r 10) slots width dir (fun addr => FreshSources domain (dequeView w) addr dir
        (w 11) e.decoded.length dataAddress rodata.length (r 10) slots width ∧
        BorrowedInputs ports svc (r 11) refs.stream e.stream.length (storageBytes dir) addr)
      a (Input.entryWork e.decoded.length ticks) body) :
    let initial := charged e.decoded.length ticks
    Input.Delivers domain refs.callback ok owner svc cpu
      (Observation domain r (body.map (ReleaseInterpreter.bodyReceipt initial))) := by
  let accepted := fun state addr =>
    Input.Separate base (r 10) width addr (storageBytes dir) ∧
    Input.OutsideOutput (standaloneArgs r) (bankBase (r 10) width addr) (storageBytes dir) ∧
    ResultAtFree text domain state (dequeView w) w (inputBase+209) routineScanSite addr
      (r 10) width (storageBytes dir) a (Input.entryWork e.decoded.length ticks) body
  let failed := fun state => CallerResult text domain state w (inputBase+209)
    (allocationError (clearLengths z (r 10)) (r 10)) false
  have gap := entry.layout.gap
  unfold Input.OutsideInput at gap
  have paths := Input.liftPaths (standaloneArgs r) (failed := failed) (done := accepted)
    (extra := BorrowedInputs ports svc (r 11) refs.stream e.stream.length (storageBytes dir))
    table entry.machine separate (by omega) abi.workSafe path (fun _ failure => failure)
      (fun _ _ space output done => ⟨space, output, done⟩)
  apply Input.Delivers.storage paths available entry.fixed.sp entry.machine entry.arg entry.layout.room
  rintro state addr valid ⟨space, output, done⟩
  obtain ⟨_, _, post, hit, arg, link, kept, resume⟩ := done.resume
  obtain ⟨back, t, ready, ram, held, _⟩ := hit.hostReturn post (p := 0) (by decide)
  apply Input.Delivers.call hit (.free link (by rw [arg]; exact valid)) ready ram held
  rw [link] at ready
  obtain ⟨deque, words⟩ := resume back t post ready ram held (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact afterDeque abi entry blank status space (.inr output) kept deque words

/-- Compare the returned register and bytes with evaluation of the
    imported wrapper and verify_input. The two memories can have different
    initial receipt contents. Both calls must agree on its presence. -/
def Imported (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (auth : CSource.ReleasePublic.Auth)
    (items : List (List UInt8)) (r t : Registers) (a : RAM) :=
  ∀ env : CSource.ReleaseVerifier.Environment, env.workspace.available →
    ∀ out : Option PooledEntry.Receipt, (out.isSome = true ↔ r 14 ≠ 0) →
      (CSource.Public.run .standalone CSource.Public.standaloneCode.val
        ⟨items.length,0⟩ none out).answer
          (CSource.Public.verifyInput CSource.Public.inputCode.val
            (CSource.Public.activeBody env ctx none host) auth true items) =
        some ⟨decide (t 10 = 1), none, out.map (fun _ => readReceipt a (r 14)), false⟩

private theorem activeEntry (env : CSource.ReleaseVerifier.Environment)
    (available : env.workspace.available) (ctx : Extensions.TxGet.Context)
    (host : ReleaseMachine.Host) (auth : CSource.ReleasePublic.Auth) (items : List Bytes) :
    CSource.ReleasePublic.standaloneEntry (CSource.Public.activeBody env ctx none host)
      auth true items =
    CSource.ReleasePublic.standalone CSource.ReleasePublic.rawBudget (Extensions.run ctx)
      host auth true items := by
  unfold CSource.ReleasePublic.standaloneEntry CSource.ReleasePublic.standalone
  cases CSource.ReleasePublic.unpack items none with
  | none => rfl
  | some e =>
    dsimp only
    split
    · rename_i valid
      have size := CSource.ReleasePublic.decoded_bounded (Bool.and_eq_true _ _ |>.mp valid).1
      cases CSource.ReleasePublic.rawBudget e with
      | none => rfl
      | some ticks =>
        have body (entry : PooledEntry.Receipt) :
            CSource.Public.activeBody env ctx none host e entry =
            (Extensions.run ctx host e.decoded e.stream entry.remaining.toNat).map
              (ReleaseInterpreter.bodyReceipt entry) :=
          CSource.PhysicalBody.runNative_eq ctx env.order env.workspace available env.scratch host
            e.decoded e.stream entry size
        simp only [PooledEntry.pooled, PooledEntry.verifyInput,
          CSource.ReleasePublic.services, ReleaseInterpreter.bodyServices, funext body]
    rfl

private theorem imported {auth : CSource.ReleasePublic.Auth} {t : Registers}
    {answer : Option PooledEntry.Receipt}
    (agrees : CSource.ReleasePublic.standalone CSource.ReleasePublic.rawBudget
      (Extensions.run ctx) host auth true items = (answer.getD {}, answer.isSome))
    (bit : t 10 = answer.isSome.toNat)
    (output : r 14 ≠ 0 → readReceipt a (r 14) = answer.getD {}) :
    Imported ctx host auth items r t a := by
  intro env available out present
  have verdict : decide (t 10 = 1) = answer.isSome := by
    rw [bit]
    cases answer <;> rfl
  rw [CSource.Public.standalone_code, CSource.Public.input_code, CSource.Public.standalone_entry,
    activeEntry env available ctx host auth items, agrees, verdict]
  cases out with
  | none => rfl
  | some prior => rw [output (present.mp rfl)]; rfl

variable {ports : Option ServicePCs}

private theorem runDeque {start cpu : Cpu} {fuel : Nat}
    (abi : ABI domain s r m base pc slots width refs e)
    (entry : Entry domain start r w a base pc (r 10) refs.wire slots width refs.stream (r 11)
      fuel e.stream e.decoded ticks)
    (blank : Input.ZeroReceipt (standaloneArgs r) a) (status : Input.workspaceOK a (r 10) = true)
    (ready : Ready cpu w (ptr (routineScanSite-365))) (ram : Covers cpu a domain)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (below : 0x1bbc0 ≤ base - 22576 - execStackDepth)
    (callbacks : ∀ pc, ports = some pc →
      Input.ServiceInput domain base (r 10) slots width (r 11) a (pc.bindHost ctx refs.user host) pc.valueAt)
    (supported : SupportedMain ports width e.decoded ticks)
    (available : ∀ dir, preflightDecision e.decoded (Input.entryWork e.decoded.length ticks) =
      .inr dir → Storage ports (serviceCalls ports refs.user ctx host)
        domain r base slots width owner refs e dir) :
    let initial := charged e.decoded.length ticks
    let body := Extensions.run ctx host e.decoded e.stream initial.remaining.toNat
    Input.Delivers domain refs.callback ok owner (serviceCalls ports refs.user ctx host) cpu
      (Observation domain r (body.map (ReleaseInterpreter.bodyReceipt initial))) := by
  have top := entry.input.top.trans entry.fixed.sp
  have low := entry.input.low
  have offset : dequeView w 2 = base-22576 := by omega
  have cells : 3080+15*width ≤ workspaceSize slots width := Nat.le_add_right _ _
  have gap := entry.gap
  have separate : Input.Separate base (r 10) width 0 0 :=
    ⟨by omega, by omega, by simp only [bankBase, if_true, residentBase]; omega, .inl rfl⟩
  cases decision : preflightDecision e.decoded (Input.entryWork e.decoded.length ticks) with
  | inl verdict =>
    apply Input.Delivers.fills (deque_main ready ram entry.input entry.space entry.layout.header)
    intro back run
    unfold MainEntry at run
    rw [decision] at run
    obtain ⟨_, _, z, writes, hit, saved, bit⟩ := run
    have kept : CallerBytes (dequeView w) (r 10) width 0 0 a z := fun _ live _ =>
      live.preflight writes
    refine afterDeque (body := Extensions.run ctx host e.decoded e.stream
        (charged e.decoded.length ticks).remaining.toNat)
      abi entry blank status separate (.inl rfl) kept ?_ ?_
    · have eq := preflightDecision.returned decision (Extensions.services ctx) host e.stream
      exact ⟨_, _, saved, bit.trans (congrArg Bool.toNat eq.symm), hit⟩
    exact preflightDecision.words decision entry.input.toDequeCaller writes
      (Extensions.services ctx) host e.stream
  | inr dir =>
    have safe := StreamSafe.pooled (by omega : 22576 ≤ base) entry.fixed.sp entry.machine
      abi.away abi.streamWork
    have run := release_sources ready ram entry.input entry.space entry.layout.header
      (entry.arg.symm ▸ entry.layout.apart) (entry.arg.symm ▸ entry.stack) decision
      (entry.origin.trans entry.arg.symm) entry.programLength entry.layout.external entry.view
      entry.outer entry.inactive (by omega) entry.layout.capacity (supported dir decision)
      entry.host offset entry.machine (by omega) abi.streamRoom safe abi.streamWork
      (by rw [offset]; exact below) ctx host callbacks
    apply Input.Delivers.fills run
    rintro back ⟨_, writes, path⟩
    rw [entry.view.pointer] at path
    exact allocated abi entry blank status separate (available dir decision)
      ((read_same _ _ (entry.input.tableAfterScan entry.space writes)).trans entry.host.table) path

/-- A linked execution from rs_verify to its caller, for all program
    bytes at full register width. The host supplies authentication and
    services. A successful allocation needs fresh storage only if that
    branch is reached. The expected receipt includes every charge. -/
theorem execute (abi : ABI domain s r m base pc slots 520 refs e)
    (packed : CSource.ReleasePublic.unpack items none = some e)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (auth : CSource.ReleasePublic.Auth)
    (services : ServicePCs) (owner : Nat)
    (callbacks : Input.ServiceInput domain base (r 10) slots 520 (r 11)
      (initial m (standaloneArgs r)) (services.bindHost ctx refs.user host) services.valueAt)
    (available : e.admissible 0 = true → auth e.decoded e.control e.annex = true →
      ∀ ticks, budget e.physical e.decoded = some ticks →
        Compute.entry e.decoded.length ≤ ticks.toNat →
        ∀ dir, preflightDecision e.decoded (Input.entryWork e.decoded.length ticks) = .inr dir →
          Storage (some services) (some (services.bindHost ctx refs.user host))
            domain r base slots 520 owner refs e dir) :
    let expected := CSource.ReleasePublic.standalone CSource.ReleasePublic.rawBudget
      (Extensions.run ctx) host auth true items
    ∃ cpu t a, Input.Execution domain refs.callback (auth e.decoded e.control e.annex)
        owner (some (services.bindHost ctx refs.user host)) s cpu ∧
      Ready cpu t (BitVec.ofNat 64 (r 1)) ∧ Preserved r t ∧
      t 10 = expected.2.toNat ∧ Covers cpu a domain ∧
      (r 14 ≠ 0 → readReceipt a (r 14) = expected.1) ∧ Imported ctx host auth items r t a := by
  have sent := direct packed
  let ok := auth e.decoded e.control e.annex
  let answer := if e.admissible 0 then result ctx host e ok else none
  have agrees : CSource.ReleasePublic.standalone CSource.ReleasePublic.rawBudget
      (Extensions.run ctx) host auth true items = (answer.getD {}, answer.isSome) := by
    unfold answer
    split
    · exact source auth ctx host packed (by assumption)
    rename_i bad
    simp only [CSource.ReleasePublic.standalone, packed, Bool.eq_false_iff.mpr bad,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [agrees]
  suffices Input.Delivers domain refs.callback ok owner (some (services.bindHost ctx refs.user host))
      s (Observation domain r answer) by
    obtain ⟨cpu, run, t, a, ready, held, bit, ram, output⟩ := this
    exact ⟨cpu, t, a, run, ready, held, bit, ram, output, imported agrees bit output⟩
  unfold answer
  split
  case isFalse => exact rejectInvalid abi sent (Bool.eq_false_iff.mpr (by assumption))
  rename_i valid
  apply drive abi sent valid ctx host ok
  intro approved start ticks fuel w a price enough entry blank status same
  obtain ⟨cpu, enter, ready, ram⟩ := entry.hit
  have body := runDeque abi entry blank status ready ram ctx host (abi.below valid) (ports := some services)
    (ok := ok) (owner := owner) (fun _ eq => by cases eq; exact callbacks.afterReservation same)
    SupportedMain.ofServices (available valid approved ticks price enough)
  obtain ⟨state, run, data⟩ := body
  refine ⟨state, run.prepend (Libc.lift enter), ?_⟩
  rw [approved, paid ctx host price enough]
  exact data

end

#print axioms sourceBudget
#print axioms source
#print axioms ABI.start
#print axioms imported
#print axioms execute
run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Standalone
