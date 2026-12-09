import RegScript.CSourceScanHeader
import RegScript.CSourceBaseExec
import RegScript.CSourceResidentSighash
import RegScript.CSourceOperand
import RegScript.Execute

namespace RegScript.CSource.MixedExec
open VM CellWrite

/-- The immutable objects are shared across every instruction and the host
can decline any signature digest request. -/
structure Env (σ : Type) where
  p : Providers σ
  d : Decoder σ
  sized : Operand.Sized d
  fetch : Operand.Fetch σ
  abi : Charge.SizeABI
  layout : Layout
  program : Bytes
  witness : Bytes
  host : Sighash.HostDigest
  ctx : Context

structure State (σ : Type) extends BaseExec.State σ where
  work : Charge.Work
  cache : Sighash.Cache
  domain : Domain := .named 1

abbrev State.base (s : State σ) : Machine := {curve := s.domain}

@[simp] theorem State.base_curve (s : State σ) : s.base.curve = s.domain := rfl

def view (e : Env σ) (s : State σ) :=
  BaseExec.machine e.d e.layout e.witness
    {s.base with work := s.work.remaining.toNat, site := s.cache.site.toNat} s.toState

def Valid (e : Env σ) (s : State σ) (sizeMax budget : Nat) : Prop :=
  s.code.Live e.program sizeMax ∧ s.stream.Live e.witness sizeMax ∧
  (∃ free, (Dest.observe e.d e.layout s.cells).Valid free) ∧ Dest.Resident e.layout s.cells.memory ∧
  s.work.spent.toNat + s.work.remaining.toNat = budget ∧ s.cache.view.Agrees e.ctx

end RegScript.CSource.MixedExec
