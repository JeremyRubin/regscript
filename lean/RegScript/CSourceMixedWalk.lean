import RegScript.CSourceMixedExec
import RegScript.CSourceScanHeader
import RegScript.CSourceStep
import RegScript.ScanPrefix

namespace RegScript.CSource.MixedExec
open VM Wire Driver Native.Execute

/-- The ordinary base arm of walk_header, executed with scan false and
layout null. Profile counters do not enter the acceptance/work receipt. -/
def headerCall (e : Env σ) (s : State σ) : Option (State σ) := do
  let (h, code) ← Reader.byte? e.program s.code
  guard (ScanHeader.isBase h)
  let (ok, paid) ← Charge.debit ScanHeader.dispatchCost s.work
  guard ok
  body e {s with code, work := paid} h

structure Instruction where
  header : UInt8
  operand : UInt8
  family : Family header

def wire : List Instruction → Bytes
  | [] => []
  | op :: ops => op.header :: op.operand :: wire ops

def code (offset : Nat) : List Instruction → List Instr
  | [] => []
  | op :: ops => .op offset op.header [op.operand] :: code (offset + 2) ops

private theorem ordinary (h : UInt8) (family : Family h) : ScanHeader.isBase h = true := by
  have all : ∀ i : Fin 256, Family i.val.toUInt8 → ScanHeader.isBase i.val.toUInt8 = true := by
    unfold Family
    decide +kernel
  simpa using all ⟨h.toNat, h.toNat_lt⟩ (by simpa using family)

private theorem header_eq (e : Env σ) (s : State σ) (op : Instruction)
    (f : ExecFrame) (pc : Nat) (tail : Bytes) {max budget : Nat}
    (good : Valid e s max budget) (small : budget < 2^32)
    (input : s.code.unread e.program = op.header :: op.operand :: tail)
    (faithful : ∀ site flag, (e.host site flag).map Subtype.val = e.ctx.sighash site.toNat flag) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next max budget ∧ view e next = vm)
      (headerCall e s) (execInstr e.ctx f (.op pc op.header [op.operand]) (view e s)) := by
  have bytes := PolicyRead.byte_step good.1
  rw [input] at bytes
  have rest := Reader.unread_skip s.code 1 e.program
  rw [input] at rest
  have room : 1 ≤ s.code.len - s.code.pos := by rw [← Reader.unread_length good.1, input]; simp
  have rc := Reader.skip_live good.1 room
  have family := op.family
  have notPolicy : op.header.toNat / 16 ≠ 11 := by rcases family with h|h <;> omega
  have baseSel := ordinary op.header op.family
  have one : ScanHeader.dispatchCost = 1 := rfl
  simp only [headerCall, bytes, guard, bind, pure, one,
    execInstr, notPolicy, if_false]
  by_cases funded : 1 ≤ s.work.remaining.toNat
  · obtain ⟨paid, debited, spent, remaining⟩ := Charge.debit_accounting s.work 1 (by
      have := good.2.2.2.2.1; omega) funded
    rw [debited]
    have g : Valid e {s with code := s.code.skip 1, work := paid} max budget :=
      ⟨rc, good.2.1, good.2.2.1, good.2.2.2.1,
       by change paid.spent.toNat + paid.remaining.toNat = budget; have := good.2.2.2.2.1; omega,
       good.2.2.2.2.2⟩
    have step := body_eq e {s with code := s.code.skip 1, work := paid} op.header op.operand tail op.family
      g small (by exact rest) faithful f.ordinals.head?
    have eq : (view e s).debit 1 = some (view e {s with code := s.code.skip 1, work := paid}) := by
      simp [Machine.debit, view, BaseExec.machine, Native.Store.view, funded, remaining]
    simpa [eq, baseSel] using step
  · simp [Charge.debit_eq, Nat.lt_of_not_ge funded, Machine.debit, view, BaseExec.machine,
      Native.Store.view, funded, failure]

private def walker (s : State σ) (scratch : Driver.Scratch) : Step.State (State σ) :=
  ⟨s.code.pos.toUInt64, s.code.len.toUInt64, 0, 0, scratch, false, 0,
   ⟨0, fun _ => none, fun _ => none, fun _ => none, 0, 0⟩, s⟩

private def helpers (e : Env σ) : Step.Helpers (State σ) where
  header := fun _ current => some <| match headerCall e current.payload with
    | some next => (.complete, walker next current.slots)
    | none => (.invalid, current)
  nextRepeat := fun _ _ _ => none

/-- Each transition executes the imported walk_step. At an active header
its callee is the source base arm and at EOF there are no pending frames. -/
def step (e : Env σ) (scratch : Driver.Scratch) (s : State σ) : Status × State σ :=
  match Step.call ⟨false, false⟩ (helpers e) (walker s scratch) with
  | some (tag, next) => (tag, next.payload)
  | none => (.invalid, s)

private theorem step_empty (e : Env σ) (s : State σ) (scratch : Driver.Scratch)
    {max : Nat} (code : s.code.Live e.program max) (atEnd : s.code.unread e.program = []) :
    step e scratch s = (.complete, s) := by
  have len := Reader.unread_length code
  rw [atEnd] at len
  have pos : s.code.pos = s.code.len := by have := code.cursor; simp at len; omega
  unfold step
  rw [Step.call_complete _ _ _ (by simp [walker, pos]) rfl]
  rfl

private theorem step_header (e : Env σ) (s : State σ) (scratch : Driver.Scratch)
    {max : Nat} (backed : s.code.Live e.program max) (abi : max < 2^64)
    (inside : s.code.unread e.program ≠ []) :
    step e scratch s = (match headerCall e s with | some next => (.more, next) | none => (.invalid, s)) := by
  have width := Reader.unread_length backed
  have pos : s.code.pos < s.code.len := by
    cases h : s.code.unread e.program <;> simp [h] at inside width <;> omega
  have lt : s.code.pos < 2^64 := by have := backed.fits; omega
  have lt' : s.code.len < 2^64 := Nat.lt_of_le_of_lt backed.fits abi
  have diff : (walker s scratch).pos ≠ (walker s scratch).limit := fun eq => by
    have := congrArg UInt64.toNat eq
    simp [walker, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' lt, UInt64.toNat_ofNat_of_lt' lt'] at this
    omega
  unfold step
  rw [Step.call_header _ _ _ diff]
  cases h : headerCall e s <;> simp [helpers, walker, h]

/-- A bounded execution of the source driver. Every completed ordinary
instruction consumes bytes, so the public byte length plus one also
covers the terminal call at EOF. -/
def execute (e : Env σ) (scratch : Driver.Scratch) : Nat → State σ → Option (State σ)
  | 0, _ => none
  | k+1, s => match step e scratch s with
    | (.more, next) => execute e scratch k next
    | (.complete, next) => some next
    | _ => none

/-- An arbitrary number of mixed instructions, starting anywhere inside a
backed program allocation. All intermediate machines are physical, including
register/stack writes, cached host results and both work counters. -/
theorem run_program (e : Env σ) (scratch : Driver.Scratch) (ops : List Instruction)
    (s : State σ) (f : ExecFrame) (pc : Nat) {max budget fuel : Nat} (enough : ops.length < fuel)
    (good : Valid e s max budget) (narrow : max < 2^64) (small : budget < 2^32)
    (starts : s.code.unread e.program = wire ops)
    (faithful : ∀ site flag, (e.host site flag).map Subtype.val = e.ctx.sighash site.toNat flag) :
    ∃ out, WalksTo (asWalkStep (step e scratch)) s out ∧ execute e scratch fuel s = out.map Prod.snd ∧
      Option.Rel (fun final vm => final.1 = .complete ∧
        Valid e final.2 max budget ∧ view e final.2 = vm)
        out (execCode e.ctx f (code pc ops) (view e s)) := by
  induction ops generalizing s pc fuel with
  | nil =>
    have done_ := step_empty e s scratch good.1 starts
    cases fuel with
    | zero => omega
    | succ fuel => exact ⟨some (.complete, s), .complete (by simp [asWalkStep, done_]),
        by simp [execute, done_], .some ⟨rfl, good, rfl⟩⟩
  | cons op ops ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have one := header_eq e s op f pc (wire ops) good small starts faithful
      have inside : s.code.unread e.program ≠ [] := by simp [starts, wire]
      have dispatch := step_header e s scratch good.1 narrow inside
      simp only [code, execCode]
      cases actual : headerCall e s with
      | none =>
        rw [actual] at one dispatch
        cases spec : execInstr e.ctx f (.op pc op.header [op.operand]) (view e s) <;> rw [spec] at one
        · exact ⟨none, .invalid (by simp [asWalkStep, dispatch]), by simp [execute, dispatch], .none⟩
        · cases one
      | some next =>
        rw [actual] at one dispatch
        cases spec : execInstr e.ctx f (.op pc op.header [op.operand]) (view e s) <;> rw [spec] at one
        · cases one
        · cases one with
          | some rel =>
            obtain ⟨bytes, valid, rfl⟩ := rel
            obtain ⟨out, runs, ran, eq⟩ := ih next (pc+2) (fuel := fuel) (by simpa using enough) valid bytes
            exact ⟨out, .more (by simp [asWalkStep, dispatch]) runs, by simpa [execute, dispatch] using ran, eq⟩

end RegScript.CSource.MixedExec
