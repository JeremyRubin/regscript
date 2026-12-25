import WalkExecAllBaseByte
import WalkExecAllBaseCalls

/-! Reduce the paid base switch to eleven independent handler bodies.
  Each starts after the checked byte branch, tail jump or direct call. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl
open Verifier CSource.Charge

variable {e : Main} {k : Scope} {base pos cursor : Nat} {b : UInt8} {args rest : Bytes}
  {s : Cpu} {a m z : RAM} {w t r : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {effects : ReleaseControl.Effects State}
  {defs : List Routine} {data : Payload}

structure BaseSites where
  base : Nat
  byte : Nat
  hash : Nat
  slice : Nat
  operand : Nat
  segments : Nat
  source : Nat

structure BaseLinks (text bytes : List Nat) (addr start : Nat) (sites : BaseSites) : Prop where
  reads : BaseReads text bytes addr start sites.base sites.byte
  tails : BaseTails (loadLinked text 0) sites.base sites.hash sites.slice
  calls : BaseCalls (loadLinked text 0) sites.base sites.operand sites.segments sites.source

variable {sites : BaseSites}

/-- The entry condition at the first handler-specific continuation. -/
def BaseReady (e : Main) (sites : BaseSites) (kind pos : Nat) (args rest : Bytes)
    (s : Cpu) (t : Registers) (m : RAM) : Prop :=
  match kind with
  | 0 | 9 | 13 =>
    let z := BaseOp.readRAM t (BaseOp.bytePos kind) (pos+1+(args++rest).length) (args++rest) m
    ∃ x xs u cost, args = x::xs ∧ xs.length = (if kind = 9 then 2 else 0) ∧
      BaseOp.ByteCaller e.domain t u (e.start+356) z ∧
      u 10 = (if kind = 0 then 0 else 1) ∧ (kind = 0 → u 11 = 1) ∧
      readLE z 1 (BaseOp.base t+BaseOp.bytePos kind) = x.toNat ∧
      Link.AtPC e.text e.domain s cost (sites.base+afterFirstByte kind) u z
  | 1 | 3 | 7 | 14 =>
    ∃ u fuel, Preserved t u ∧ u 10 = t 10 ∧ u 11 = t 11 ∧
      u 12 = (if kind = 3 then 48 else kind) ∧ u 13 = t 13 ∧
      Link.AtPC e.text e.domain s fuel (if kind = 3 then sites.slice else sites.hash) u m
  | 4 | 10 =>
    let z := if kind = 4 then m else reductionRAM t m
    ∃ u fuel, BaseInvoke e.domain t u (e.start+356)
      (sites.base + if kind = 4 then 178 else 44) (t 11) z ∧
      Link.AtPC e.text e.domain s fuel sites.operand u z
  | 6 =>
    ∃ u fuel, BaseInvoke e.domain t u (e.start+356) (sites.base+83) (t 11) m ∧
      u 13 = BaseOp.base t+1568 ∧ Link.AtPC e.text e.domain s fuel sites.segments u m
  | 12 =>
    ∃ u fuel, BaseInvoke e.domain t u (e.start+356) (sites.base+259) (t 13) m ∧
      Link.AtPC e.text e.domain s fuel sites.source u m
  | _ => False

theorem BaseEntry.ready (h : BaseEntry e sites.base k pos b args rest s w t r m work calls)
    (links : BaseLinks e.text e.bytes e.addr e.start sites) (route : handler b = 206) :
    BaseReady e sites (b.toNat/16) pos args rest s t m := by
  have allowed := ((baseRoute b).mp route).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  have image := links.reads.leaf.toImage
  by_cases first : BaseOp.firstByte (b.toNat/16)
  · have hit := h.firstByte links.reads first
    rcases first with eq|eq|eq <;> rw [eq] at hit ⊢ <;> exact hit
  by_cases tail : b.toNat/16 = 1 ∨ b.toNat/16 = 7 ∨ b.toNat/16 = 14 ∨ b.toNat/16 = 3
  · have hit := h.tail links.tails image tail
    rcases tail with eq|eq|eq|eq <;> rw [eq] at hit ⊢ <;> exact hit
  by_cases read : b.toNat/16 = 4 ∨ b.toNat/16 = 10
  · have hit := h.readOperand links.calls image read
    rcases read with eq|eq <;> rw [eq] at hit ⊢ <;> exact hit
  unfold BaseOp.firstByte at first
  rcases show b.toNat/16 = 6 ∨ b.toNat/16 = 12 by omega with eq|eq <;> rw [eq]
  · exact h.join links.calls image eq
  exact h.equal links.calls image eq

def BaseBody (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (sites : BaseSites) (kind : Nat) :=
  ∀ {k pos b args rest st s a z work calls cursor w t r m},
    UInt8.toNat b / 16 = kind → handler b = 206 →
    Paid e (invariant e data) k pos b (args++rest) st s a z work calls cursor w →
    BeforeArgs e.v m a →
    BaseEntry e sites.base k pos b args rest s w t r m (Batch.unitCost work) (calls+1) →
    BaseReady e sites kind pos args rest s t m →
    Run (e.model (invariant e data) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (invariant e data) k (pos+1+args.length) rest)

/-- A base operation that may call the installed service table. -/
def ServiceBaseBody (svc : Link.Services) (e : Main) (data : Payload)
    (effects : ReleaseControl.Effects State) (defs : List Routine) (sites : BaseSites) (kind : Nat) :=
  ∀ {k pos b args rest st s a z work calls cursor w t r m},
    UInt8.toNat b / 16 = kind →
    Paid e (invariant e data) k pos b (args++rest) st s a z work calls cursor w →
    BeforeArgs e.v m a →
    BaseEntry e sites.base k pos b args rest s w t r m (Batch.unitCost work) (calls+1) →
    BaseReady e sites kind pos args rest s t m →
    ServiceRun svc (e.model (invariant e data) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (invariant e data) k (pos+1+args.length) rest)

structure BaseBodies (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (sites : BaseSites) : Prop where
  path : BaseBody e data effects defs sites 7
  sighash : BaseBody e data effects defs sites 13
  chain : BaseBody e data effects defs sites 14

structure LinkedBase (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (sites : BaseSites) : Prop where
  read : BaseBody e data effects defs sites 0
  joinBits : BaseBody e data effects defs sites 4
  join : BaseBody e data effects defs sites 6
  digits : BaseBody e data effects defs sites 9
  reduction : BaseBody e data effects defs sites 10
  equal : BaseBody e data effects defs sites 12

theorem BaseBodies.step {svc : Link.Services} (bodies : BaseBodies e data effects defs sites)
    (known : LinkedBase e data effects defs sites)
    (hash : ServiceBaseBody svc e data effects defs sites 1)
    (short : BaseBody e data effects defs sites 3)
    (links : BaseLinks e.text e.bytes e.addr e.start sites) (route : handler b = 206) :
    BaseStep svc e data effects defs sites.base k pos b args rest := by
  intro st s a z work calls cursor w t r m paid kept h
  have ready := h.ready links route
  have allowed := ((baseRoute b).mp route).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq] at ready
  · exact Run.services (known.read eq route paid kept h ready)
  · exact hash eq paid kept h ready
  · exact Run.services (short eq route paid kept h ready)
  · exact Run.services (known.joinBits eq route paid kept h ready)
  · exact Run.services (known.join eq route paid kept h ready)
  · exact Run.services (bodies.path eq route paid kept h ready)
  · exact Run.services (known.digits eq route paid kept h ready)
  · exact Run.services (known.reduction eq route paid kept h ready)
  · exact Run.services (known.equal eq route paid kept h ready)
  · exact Run.services (bodies.sighash eq route paid kept h ready)
  exact Run.services (bodies.chain eq route paid kept h ready)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
