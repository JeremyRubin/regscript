import WalkExecAllTapEntry
import WalkExecAllArithModel
import ExecTapBoundary

/-! The first operand must be a 32-byte node. Both the source bytes and the original bank reference remain available until the writer returns. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {b kind : UInt8} {work : Work} {calls : UInt32} {bs args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {v q r : Registers} {src id sel : UInt8} {p start word sha : Nat} {xs : Bytes}
open ExtensionOp

structure TapLive (e : Main) (v q : Registers) (pc : Nat) (m : RAM) : Prop
    extends Tap.Frame e.domain v q pc m where
  state : q 9 = v 10
  dst : q 8 = v 12
  reader : q 18 = v 11

theorem TapLive.temp (h : TapLive e v q pc m) (i x : Nat)
    (allowed : volatile i = true ∨ i = 1) : TapLive e v (put q i x) pc m := by
  have ne : i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 18 := by simp [volatile] at allowed; omega
  exact ⟨h.toFrame.put i x (allowed.imp_right (by simp [Tap.slots]; omega)),
    (if_neg (Ne.symm ne.1)).trans h.state, (if_neg (Ne.symm ne.2.1)).trans h.dst,
    (if_neg (Ne.symm ne.2.2)).trans h.reader⟩

theorem TapLive.keep (h : TapLive e v q pc m) (kept : Preserved q r)
    (same : ∀ i, Tap.base v+168 ≤ i → i < v 2 → a i = m i) :
    TapLive e v r pc a :=
  ⟨h.toFrame.keep kept same, (kept 9 rfl).trans h.state, (kept 8 rfl).trans h.dst,
    (kept 18 rfl).trans h.reader⟩

structure TapSource (e : Main) (v : Registers) (m : RAM) (p : Nat) (xs : Bytes) : Prop where
  node : Tap.Node e.domain (Tap.base v) m p xs
  valid : SegmentValid e p xs.length
  writer : ∀ r, WriterSource e r p xs
  safe : p+xs.length ≤ e.v 10+28 ∨ e.v 10+36 ≤ p

def TapNodeRead (e : Main) (s : Cpu) (w t v : Registers) (ext start lengths storage : Nat)
    (k : Scope) (pos : Nat) (rest : Bytes) (b : UInt8) (st : State) (work : Work)
    (calls : UInt32) (cursor : Nat) : Option Bytes → Prop
  | none => e.result none s
  | some xs => ∃ q z n p, TapCaller e w t v b z ∧
      WriteState e lengths storage k pos rest st z work calls cursor ∧
      TapLive e v q (ext+435) z ∧ TapSource e v z p xs ∧
      Link.AtPC e.text e.domain s n (start+26) q z

def TapRead (e : Main) (s : Cpu) (w t : Registers) (ext start lengths storage : Nat)
    (k : Scope) (pos : Nat) (rest : Bytes) (b : UInt8) (st : State) (work : Work)
    (calls : UInt32) (cursor : Nat) (id : UInt8) : Option (Bytes × UInt64) → Prop
  | none => e.result none s
  | some (xs, d) => ∃ v q z n p, TapCaller e w t v b z ∧
      WriteState e lengths storage k pos rest st z work calls cursor ∧
      Tap.Input e.domain v q (ext+435) z p xs id.toNat d.toNat ∧
      SegmentValid e p xs.length ∧ (∀ r, WriterSource e r p xs) ∧
      (p+xs.length ≤ e.v 10+28 ∨ e.v 10+36 ≤ p) ∧
      Link.AtPC e.text e.domain s n (start+37) q z

theorem TapLive.checked
    (live : TapLive e v q pc m)
    (code : Tap.Code (loadLinked e.text 0) start sites.byte sites.operand word sha writer)
    (image : Link.Image e.text)
    (hit : Link.AtPC e.text e.domain s fuel (start+20) q m) (one : q 10 = 1)
    (size : readLE m 8 (Tap.base v+160) = xs.length) :
    ∃ u n, TapLive e v u pc m ∧ u 10 = 0 ∧
      Link.AtPC e.text e.domain s n (if xs.length = 32 then start+26 else start+203) u m := by
  have step := code.read rv q
  dsimp only at step
  rw [one, if_neg (by decide)] at step
  have first := hit.then_tail image (by decide) step
  let r := Tap.readRegs rv q
  have active : TapLive e v r pc m :=
    (live.temp 11 _ (.inl rfl)).temp 10 _ (.inl rfl)
  refine ⟨Tap.sizeRegs rv r xs.length, fuel+3+3,
    (active.temp 11 _ (.inl rfl)).temp 12 _ (.inl rfl), rfl, ?_⟩
  apply first.then_segment image (by decide)
  rw [code.size, show Tap.readRegs rv q 2 = Tap.base v from active.sp,
    live.stack.space.addr (k := 160) (by decide)]
  refine Link.Reaches.load (live.stack.space.slot (k := 160) (size := 8) (by decide)) size ?_
  dsimp only
  rw [show rv.plus 0 32 = 32 from rfl]
  by_cases eq : xs.length = 32
  · rw [if_pos eq, if_neg (show ¬ xs.length ≠ 32 from fun h => h eq)]; exact Link.Reaches.tail _ _ _ _
  rw [if_neg eq, if_pos eq]; exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
