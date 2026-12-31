import RegScript.Nano.Symbolic.ActiveDispatch
import RegScript.Nano.Receipt.Pooled
import RegScript.Nano.Directory
import RegScript.Nano.Program.ActiveScan
import RegScript.ReleaseRemaining

namespace RegScript.NanoBase.Symbolic.Receipt
open Std.Tactic.BVDecide ShaMessage ReleaseControl
private def definitions (d : ReleaseControl.Directory) :=
  scanDefinitions summarize (fun body => ActiveScan.scan d (some body.1) body.2)
    (d.starts.2.zip d.routines)

private theorem definitions_eq (d : ReleaseControl.Directory) :
    definitions d = definitionsUsing Extensions.reader d := by
  simp only [definitions, ActiveScan.scan_eq, ActiveScan.reader_eq, definitionsUsing]

/-- Return the complete exit state. A marker exits before the
stream check and retains the balance just after the directory charge. -/
def statesWith (b : Program.Backend σ) (empty : σ → Bool)
    (ctx : VM.Context) (program : Bytes) (length budget : Nat) : Paths σ :=
  match Directory.parse program with
  | none => .reject
  | some (d,cost) =>
    if cost ≤ budget then
      let entry := b.start d length (budget-cost)
      match definitions d with
      | none => .reject
      | some .success => .done entry
      | some (.ready defs) =>
        match ActiveScan.scan d none d.main with
        | .invalid => .reject
        | .success => .done entry
        | .code main => do
          let c := b.compiler (releaseHost ctx program) d
          let s ← Control.block c (Control.invokeFuel c defs defs.length) [] 0 entry main
          if empty s then .done s else .reject
    else .reject

theorem statesWith_eq {b : Program.Backend σ} {empty : σ → Bool}
    {R : σ → ReleaseMachine.State → Prop} (tx : Extensions.TxGet.Context) (ctx : VM.Context)
    (program : Bytes) (budget : Nat) (w : Vector UInt8 n)
    (ok : Program.Correct b (Extensions.services tx) (releaseHost ctx program) w R)
    (done : ∀ x y, R x y → empty x = y.stream.isEmpty) :
    Option.Rel R ((statesWith b empty ctx program n budget).eval (assignment w))
      (Extensions.run tx (releaseHost ctx program) program w.toList budget) := by
  unfold statesWith Extensions.run ReleaseInterpreter.runWithEffects
  simp only [Directory.parse_eq, definitions_eq, ActiveScan.scan_eq, ActiveScan.reader_eq]
  cases ReleaseDirectory.parse program with
  | none => exact .none
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    simp only [bind, Option.bind_some, guard]
    split
    · simp only [pure, Option.bind_some]
      have input := ok.start d (budget-cost)
      cases definitionsUsing Extensions.reader d with
      | none => exact .none
      | some defs =>
        cases defs with
        | success => exact .some input
        | ready routines =>
          simp only [Option.bind_some]
          cases scan d none d.main Extensions.reader with
          | invalid => exact .none
          | success => exact .some input
          | code main =>
            have walked := Control.block_correct (ok.compiler d)
              (Control.invoke_correct (ok.compiler d) routines routines.length) [] 0 _ _ input main
            apply Paths.bind_rel walked
            intro x y h
            rw [done x y h]
            cases y.stream.isEmpty with
            | false => exact .none
            | true => exact .some h
    · exact .none

def states (tx : Extensions.TxGet.Context) :=
  statesWith (backend (activeOrdinary tx)) (fun s => s.stream.isEmpty)

theorem states_eq (tx : Extensions.TxGet.Context) (ctx : VM.Context) (program : Bytes)
    (budget : Nat) (w : Vector UInt8 n) :
    Option.Rel (Represents (assignment w) (releaseHost ctx program).context)
      ((states tx ctx program n budget).eval (assignment w))
      (Extensions.run tx (releaseHost ctx program) program w.toList budget) :=
  statesWith_eq tx ctx program budget w
    (activeBackend_eq tx (releaseHost ctx program) w rfl rfl) (fun _ _ h => exhausted_eq h)

private def remaining : Ticks → BVExpr 32
  | .known k => .const (BitVec.ofNat 32 k)
  | .word x => .extract 0 32 x

private theorem remaining_eq (env : BVExpr.Assignment) (ticks : Ticks) :
    (remaining ticks).eval env = BitVec.ofNat 32 (ticks.eval env) := by
  cases ticks with
  | known => rfl
  | word x =>
    simp [remaining, Ticks.eval, BitVec.extractLsb']

private def counters (s : State) : BVExpr 128 :=
  .append s.hashBlocks (.append s.hashCalls (.append s.dispatched (remaining s.remaining) rfl) rfl) rfl

/-- The high bit marks acceptance. The five public words are spent,
hash blocks, hash calls, dispatches and the remaining balance. -/
def success (e : PooledEntry.Receipt) (s : State) : BVExpr 161 :=
  let delta := BVExpr.bin (.const e.remaining.toBitVec) .add
    (.bin (.un .not (remaining s.remaining)) .add (.const 1))
  let spent := BVExpr.bin (.const e.spent.toBitVec) .add delta
  .append (.const 1#1) (.append spent (counters s) rfl) rfl

private theorem decode_success (z : BitVec 32) (c : ExecMeter.Counters) :
    FinalReceipt.decode (1#1 ++ (z ++ ExecMeter.encode c)) =
      ⟨true, c.remaining, ⟨⟨z⟩, c.remaining, c.dispatched, c.calls, c.blocks⟩⟩ := by
  have hi : (1#1 ++ (z ++ ExecMeter.encode c)).getLsbD 160 = true := by
    rw [BitVec.getLsbD_append]; rfl
  have lo : (1#1 ++ (z ++ ExecMeter.encode c)).extractLsb' 0 128 = ExecMeter.encode c := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_right]
  have sp : (1#1 ++ (z ++ ExecMeter.encode c)).extractLsb' 128 32 = z := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_left]
  simp only [FinalReceipt.decode, hi, lo, sp, ExecMeter.unpack_encode]

private theorem success_eq {env : BVExpr.Assignment} {ctx : VM.Context}
    {s : State} {t : ReleaseMachine.State} (e : PooledEntry.Receipt)
    (h : Represents env ctx s t) (bound : t.remaining ≤ e.remaining.toNat) :
    FinalReceipt.decode ((success e s).eval env) = FinalReceipt.fromState e t := by
  have low := Nat.lt_of_le_of_lt bound e.remaining.toNat_lt
  have fits : t.remaining.toUInt32.toNat = t.remaining := UInt32.toNat_ofNat_of_lt' low
  have le : t.remaining.toUInt32 ≤ e.remaining := by rw [UInt32.le_iff_toNat_le, fits]; exact bound
  have delta : e.remaining - t.remaining.toUInt32 = (e.remaining.toNat - t.remaining).toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le _ _ le, fits, UInt32.toNat_ofNat_of_lt']
    exact Nat.lt_of_le_of_lt (Nat.sub_le ..) e.remaining.toNat_lt
  have meter : (counters s).eval env = ExecMeter.encode (ExecMeter.ofState t) := by
    simp only [counters, BVExpr.eval_append, remaining_eq, h.remaining, h.hashCalls,
      h.hashBlocks, h.dispatched]
    rfl
  have sub (x y : BitVec 32) : x + (~~~y + 1) = x - y := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]; rfl
  simp only [success, BVExpr.eval_append, meter, BVExpr.eval_bin, BVBinOp.eval_add, BVExpr.eval_un,
    BVUnOp.eval_not, BVExpr.eval_const, remaining_eq, h.remaining, sub,
    decode_success, FinalReceipt.fromState_eq, ReleaseInterpreter.bodyReceipt, ← delta]
  rfl

def publish (e : PooledEntry.Receipt) : Paths State → BVExpr 161
  | .reject => .const 0
  | .done s => success e s
  | .split p yes no => HeaderFacts.select (predicateBit p) (publish e yes) (publish e no)

private theorem publish_eq (env : BVExpr.Assignment) (e : PooledEntry.Receipt) (p : Paths State) :
    (publish e p).eval env =
      ((p.eval env).map fun s => (success e s).eval env).getD 0 := by
  induction p with
  | reject | done => rfl
  | split test yes no hy hn =>
    simp only [publish, Paths.eval, HeaderFacts.select_eq, predicateBit_eq, hy, hn]
    split <;> rfl

def circuit (tx : Extensions.TxGet.Context) (ctx : VM.Context) (program : Bytes)
    (length : Nat) (e : PooledEntry.Receipt) : BVExpr 161 :=
  publish e (states tx ctx program length e.remaining.toNat)

theorem decode_zero : FinalReceipt.decode 0 = CSource.ReleasePublic.zero := by decide +kernel

theorem circuit_eq (tx : Extensions.TxGet.Context) (ctx : VM.Context) (program : Bytes)
    (e : PooledEntry.Receipt) (w : Vector UInt8 n) :
    FinalReceipt.decode ((circuit tx ctx program n e).eval (assignment w)) =
      ((Extensions.run tx (releaseHost ctx program) program w.toList e.remaining.toNat).map
        (FinalReceipt.fromState e)).getD CSource.ReleasePublic.zero := by
  rw [circuit, publish_eq]
  have eq := states_eq tx ctx program e.remaining.toNat w
  generalize (states tx ctx program n e.remaining.toNat).eval (assignment w) = p at eq ⊢
  generalize ran : Extensions.run tx (releaseHost ctx program) program w.toList e.remaining.toNat = r at eq ⊢
  cases eq with
  | none => exact decode_zero
  | some h => exact success_eq e h (ReleaseMachine.activeCounters _ _ _ _ _ _ ran).1

end RegScript.NanoBase.Symbolic.Receipt
