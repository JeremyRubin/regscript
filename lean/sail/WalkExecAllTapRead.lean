import WalkExecAllTapNode
import WalkExecAllTapDepth

/-! The helper reads an exact-width node, an immediate bank number and a numeric depth selector before touching the deque. -/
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

theorem BaseHandler.tapRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (route : Tap.Route (loadLinked e.text 0) ext start)
    (code : Tap.Code (loadLinked e.text 0) start sites.byte sites.operand word sha writer)
    (resolve : ExtensionOp.Word.Code (loadLinked e.text 0) word sites.byte sites.source)
    (back : address (word+17) < 2^64)
    (below : 0x1cbb0 ≤ e.v 2-execStackDepth)
    (dst : b.toNat%16 < 15)
    (entry : ExtensionEntry e lengths storage k pos (src::id::sel::rest) b st s a m work calls
      cursor (ext+131) w t u) :
    TapRead e s w t ext start lengths storage k (pos+3) rest b st work calls cursor id (do
      let node ← SourceOp.value st.registers st.banks k.ids.head? src
      guard (node.length = 32)
      let depth ← Replay.number st k.ids.head? sel
      return (node, depth)) := by
  obtain ⟨v, _, caller, stack, hit⟩ := handler.tapEnter simple route below dst entry
  have run := handler.tapFirst layout route code entry.ready caller stack hit
  unfold tapNode at run
  cases value : SourceOp.value st.registers st.banks k.ids.head? src with
  | none =>
    rw [value] at run
    exact run
  | some xs =>
    rw [value] at run
    simp only [bind, Option.bind_some, guard] at run ⊢
    by_cases size : xs.length = 32
    · rw [if_pos size] at run ⊢
      obtain ⟨q, z, _, _, saved, ready, live, source, next⟩ := run
      obtain ⟨_, _, _, outer, current, active, kept, bank, done⟩ :=
        handler.tapBank code ready saved live source next
      exact handler.tapDepth layout route code resolve back current outer active kept bank done
    rw [if_neg size] at run ⊢
    exact run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
