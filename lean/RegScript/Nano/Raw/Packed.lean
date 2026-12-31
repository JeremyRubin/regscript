import RegScript.Nano.Raw.Active
import RegScript.Nano.Symbolic.Packed
import RegScript.Nano.Bank.ActiveEffects

namespace RegScript.NanoBase.RawSpend.Active.Packed
open ReleaseHost ShaMessage PooledEntry

/-- The packed evaluator shares admission, scanning, the call compiler
and the instruction walk with the closed stream circuit. It materializes
word values between instructions and publishes the receipt through the
meter circuit, avoiding one large gate graph for long hash chains. -/
private def evaluate (w : Vector UInt8 n) (tx : Extensions.TxGet.Context)
    (ctx : VM.Context) (program : Bytes) (e : Receipt) : Observation :=
  let b := Symbolic.Packed.backend (Bank.activeEffects tx) w
  let done := Symbolic.Receipt.statesWith b (fun s => s.stream.isEmpty)
    ctx program n e.remaining.toNat
  ((done.eval (assignment w)).map (FinalReceipt.fromState e)).getD CSource.ReleasePublic.zero

private theorem evaluate_eq (w : Vector UInt8 n) (tx : Extensions.TxGet.Context)
    (ctx : VM.Context) (program : Bytes) (e : Receipt) :
    evaluate w tx ctx program e =
      FinalReceipt.decode (Symbolic.ReceiptBody.execute
        (Symbolic.Receipt.circuit tx ctx program n e) w) := by
  rw [Symbolic.ReceiptBody.execute_eq, Symbolic.Receipt.circuit_eq]
  have ok := Symbolic.Packed.backend_eq (Bank.activeEffects tx) (Symbolic.releaseHost ctx program) w
  rw [Bank.activeEffects_eq] at ok
  have h := Symbolic.Receipt.statesWith_eq (empty := fun s : ReleaseMachine.State => s.stream.isEmpty)
    tx ctx program e.remaining.toNat w ok (fun _ _ eq => eq ▸ rfl)
  have rel {x y : Option ReleaseMachine.State} (same : Option.Rel Eq x y) : x = y := by
    cases same with
    | none => rfl
    | some eq => exact congrArg some eq
  simp only [evaluate, Bank.activeEffects_eq, rel h]

private def spend (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (paths : ReleaseHost.Paths tx)
    (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) : Observation :=
  prepare decode tx idx paths stream.length item control annex ticks CSource.ReleasePublic.zero
    (evaluate stream.toArray.toVector)

private theorem spend_eq : spend = Active.spend := by
  funext decode tx idx paths stream item control annex ticks
  unfold spend Active.spend expression prepare
  split
  · dsimp only
    split
    · rw [Symbolic.ReceiptBody.execute_eq]
      exact Symbolic.Receipt.decode_zero.symm
    · split
      · rw [Symbolic.ReceiptBody.execute_eq]
        exact Symbolic.Receipt.decode_zero.symm
      · exact evaluate_eq _ _ _ _ _
  · rw [Symbolic.ReceiptBody.execute_eq]
    exact Symbolic.Receipt.decode_zero.symm

def verify := verifyWith spend

theorem verify_eq (decode : Decoder) : verify decode = Active.verify decode := by
  rw [verify, spend_eq, Active.verify]

end RegScript.NanoBase.RawSpend.Active.Packed
