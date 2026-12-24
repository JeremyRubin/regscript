import WalkHeaderAdmission

/-! Preflight from the initial reader for programs without a funded
  explicit bank table. The machine pays before parsing descriptors. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n : Nat}
  {hdr : Compute.Header} {xs : ReleaseDirectory.Wire} {program : List UInt8}
  {work next : Work}

def preflightRAM (v : Registers) (m : RAM) (program : List UInt8) (work : Work) : RAM :=
  match admitHeader program work with
  | none => m
  | some (_,_,next) => receipt v m next

def preflightDecision (program : List UInt8) (work : Work) : Bool ⊕ ReleaseControl.Directory :=
  if (admitHeader program work).isSome then programDecision program else .inl false

theorem HeaderCode.implicit (header : HeaderCode text site)
    (charge : HeaderDebit (loadLinked text 0) site)
    (setup : ImplicitBank (loadLinked text 0) site) (endCode : BankEnd (loadLinked text 0) site)
    (code : DirectoryCode text site addr bytes)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin program.length)
    (input : FieldReader v m origin program.length (program.map UInt8.toFin))
    (hit : Link.AtPC text domain s fuel (site-329) w m)
    (data : HeaderMemory domain v m program origin addr bytes work workspace)
    (frame : DequeFrame domain v w caller pc m) (lenReg : w 9 = program.length)
    (zero : ∀ hdr xs next, admitHeader program work = some (hdr,xs,next) → hdr.banks = 0) :
    Outcome text domain s v caller pc (preflightRAM v m program work) site
      program origin addr bytes (preflightDecision program work) := by
  have start := header.admit charge code args bounds input hit data frame lenReg
  unfold preflightRAM preflightDecision
  cases read : admitHeader program work with
  | none => rw [read] at start; exact start
  | some triple =>
    obtain ⟨hdr,xs,next⟩ := triple
    rw [read] at start
    obtain ⟨_, _, _, entry, writes, bank⟩ := start
    have noBanks := zero hdr xs next read
    rw [if_pos noBanks] at entry
    exact (setup.outcome endCode code bank.args bank.bounds entry bank.pointer bank.room
      bank.data bank.cursors bank.length bank.count bank.small bank.input bank.frame bank.read
      noBanks bank.high bank.clear).prior writes

/-- A successful directory parse exposes the exact same fee as the
    earlier debit. A failed parse may already have incurred a charge. -/
theorem parsedDecision {dir : ReleaseControl.Directory}
    (parsed : ReleaseDirectory.parse program = some (dir,n)) :
    preflightDecision program work =
      if work.remaining.toNat < n then .inl false else scanDecision dir := by
  unfold preflightDecision admitHeader programDecision
  rw [parsed]
  unfold ReleaseDirectory.parse ReleaseDirectory.layout at parsed
  cases read : Compute.readHeader (program.map UInt8.toFin) with
  | none => simp [read] at parsed
  | some pair =>
    obtain ⟨hdr,xs⟩ := pair
    rw [read] at parsed
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at parsed
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := parsed
    simp only [Option.bind_eq_bind, Option.bind_some, headerCost, debit_eq]
    split <;> rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
