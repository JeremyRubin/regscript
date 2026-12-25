import WalkExecAllEvents
import WalkExecAllCounters

/-! Control preserves the data model. Save a proof about the enclosing
  range when entering a child so that an arbitrary sequence of handler
  calls can return to exactly that suffix. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge Native.Execute

variable {e : Main} {k parent : Scope} {pos j cursor stop i : Nat} {wire tail body rest : Bytes}
  {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {st : State}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader : Nat} {last sel : UInt8}

def Main.suffix (e : Main) (k : Scope) (pos : Nat) (rest : Bytes) :=
  (k.reader e.activation e.dir pos rest).valid e.program ∧
    (k.reader e.activation e.dir pos rest).rest e.program = rest

def Scope.backed (e : Main) : Scope → Prop
  | .root .. => True
  | .arm outer stop rest => outer.backed e ∧ e.suffix outer stop rest
  | .visit outer start _ body rest _ =>
    outer.backed e ∧ e.suffix outer (start+body.length) rest ∧
      e.suffix outer start body ∧ 0 < body.length ∧ body.length < 256

theorem Scope.limits {a : Activation} (root : k.aligned a) :
    k.depth.branches = Native.Execute.ifs (k.saved a) ∧ k.depth.loops = k.ids.length := by
  rw [(Scope.depths root).1]
  induction k with
  | root => exact ⟨rfl, rfl⟩
  | arm outer stop rest ih =>
    exact ⟨congrArg Nat.succ (ih root).1, (ih root).2⟩
  | visit outer start last body rest i ih =>
    exact ⟨(ih root).1, congrArg Nat.succ (ih root).2⟩

abbrev Payload := State → RAM → Prop

def invariant (e : Main) (data : Payload) : DataInvariant :=
  fun k _ _ st a => k.backed e ∧ data st a

def chargedState (st : State) (cost ticks : Nat) :=
  {st with remaining := st.remaining-cost, dispatched := st.dispatched+ticks}

structure Control (e : Main) (data : Payload) : Prop where
  entry : DequeCaller e.domain e.v e.caller e.pc
  keep : ∀ {st a z cost ticks}, data st a → RangeWrites e.v z a → cost ≤ st.remaining →
    data (chargedState st cost ticks) z
  reads : ∀ {st a}, data st a → OperandReads e.text e.domain e.v a st.registers st.banks

variable {data : Payload} {cost ticks : Nat}

theorem Metadata.control {d : VM.Domain} {c : CSource.Sighash.Cache} (old : Metadata e a d c)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (writes : RangeWrites e.v z a) :
    Metadata e z d c := by
  have := entry.top
  have := entry.high
  have := entry.machine
  apply old.keep
  · exact fun i field => writes i (by omega) (by omega) (by omega) (by omega)
  · exact fun i live => writes i (by omega) (by omega) (by omega) (by omega)
  · apply old.active.keep
    · exact fun i lo hi => writes i (by omega) (by omega) (by omega) (by omega)
    exact CallerBytes.store (fun _ _ _ => rfl) writes.store
  exact old.cache.keep fun i lo hi => writes i (by omega) (by omega) (by omega) (by omega)

theorem Control.advance (h : Control e data)
    (before : Boundary e k pos wire st s a work calls cursor)
    (values : data st a) (writes : RangeWrites e.v z a) (paid : cost ≤ st.remaining)
    (walk : AtCursor e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
      e.dir.routines.length e.addr e.bytes (parent.reader e.activation e.dir j rest) e.activation.stack (parent.saved e.activation) parent.ids z
        (bodyCost work cost) (calls+ticks.toUInt32))
    (root : parent.aligned e.activation) (safe : parent.backed e)
    (head : (parent.reader e.activation e.dir j rest).rest e.program = rest) (idle : Inactive e.v z parent.ids) :
    e.live (invariant e data) parent j rest (chargedState st cost ticks) s := by
  refine ⟨z, _, _, cursor, ⟨walk, root, Nat.le_trans (Nat.sub_le _ _) before.bound,
    head, idle, writes.stream h.entry before.stream, before.remaining, ?_,
    before.kept.store writes.store, before.metadata.control h.entry writes⟩, safe, h.keep values writes paid⟩
  exact before.words.charged before.bound before.balance.symm paid before.walk.1.2.budget
    walk.1.2.budget (writes.hash h.entry)

theorem Control.resume (h : Control e data)
    (before : Boundary e k pos wire st s a work calls cursor)
    (values : data st a) (writes : ControlWrites e.v z a)
    (walk : AtCursor e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
      e.dir.routines.length e.addr e.bytes (parent.reader e.activation e.dir j rest) e.activation.stack (parent.saved e.activation) parent.ids z
        work calls)
    (root : parent.aligned e.activation) (safe : parent.backed e) (suffix : e.suffix parent j rest)
    (idle : Inactive e.v z parent.ids) :
    e.live (invariant e data) parent j rest st s := by
  have eq : chargedState st 0 0 = st := rfl
  have run := h.advance (cost := 0) (ticks := 0) (parent := parent) (j := j) (rest := rest)
    before values writes.range (Nat.zero_le _) (by simpa [bodyCost] using walk)
    root safe suffix.2 idle
  rwa [eq] at run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
