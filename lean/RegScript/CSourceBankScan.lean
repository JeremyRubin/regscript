import RegScript.CSource.Bank.ScanFields
import RegScript.CSource.Header.Bank
import RegScript.CSource.Header.Completion
import RegScript.CSource.Header.BankRead
import RegScript.ReleaseControl
import RegScript.CSource.Walk.Code

namespace RegScript.CSource.BankScan
open ReleaseControl
open HeaderBankRead (Rules rules fields)
open RestrictedC.Verifier.Walk (scanDequeOp)

theorem read_iff (t : Tree) : Clang.read t = Dispatch.lookup "scan_deque_op" ↔
    t = scanDequeOp.tree false :=
  Dispatch.generator_iff (Walk.generated scanDequeOp ⟨7,by decide⟩ rfl) t

theorem selected : (Dispatch.lookup "scan_deque_op").bind HeaderBankRead.decode = some rules := by
  rw [← (read_iff _).mpr rfl,HeaderBankRead.round_trip]

def operands (bindings : Bytes) (dst kind : Nat) (mem : Bytes) (r : Reader) : Option Frame := do
  guard (!HeaderBank.plan.rejects dst (cEnumValue! "RS_REGISTERS"))
  let plan := ((Dispatch.lookup "scan_deque_op").bind HeaderBankRead.decode).get
    (Option.isSome_of_eq_some selected)
  HeaderCompletion.scan HeaderBank.plan.result (scanFields plan bindings dst kind mem r)

theorem operands_eq {bindings mem : Bytes} {r : Reader} {max : Nat} (live : r.Live mem max)
    (dst kind : Nat) (nibble : dst < 16) :
    operands bindings dst kind mem r = bankFrame bindings dst kind (r.unread mem) := by
  have allowed : (!HeaderBank.plan.rejects dst (cEnumValue! "RS_REGISTERS")) = true ↔ dst < 15 :=
    HeaderBank.allowed (Nat.le_of_lt_succ nibble)
  simp only [operands,Option.get_of_eq_some _ selected,HeaderCompletion.scan_eq HeaderBank.result_eq]
  by_cases reg : dst < 15
  · simp only [guard,allowed,reg,↓reduceIte,pure_bind]
    exact scanFields_eq live bindings reg kind
  · simp [bankFrame,reg,guard,failure,allowed]

end RegScript.CSource.BankScan
