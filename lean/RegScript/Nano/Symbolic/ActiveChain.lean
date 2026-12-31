import RegScript.Extensions.Instructions
import RegScript.Nano.Symbolic.Chain

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

private def chainState (os : List Nat) (sel : UInt8) (size : Nat) (k : Value → Handler) : Handler :=
  if sel = 0xff then stream size k else selected os sel k

private theorem chainState_eq (os : List Nat) (sel : UInt8) (size : Nat)
    {env : BVExpr.Assignment} {ctx : VM.Context}
    {k : Value → Handler} {g : Bytes → ReleaseMachine.Op Unit}
    (step : ∀ v, Correct env ctx (k v) (g (readValue env v))) :
    Correct env ctx (chainState os sel size k)
      (if sel = 0xff then ReleaseMachine.takeStream size >>= g else ReleaseMachine.source os.head? sel >>= g) := by
  unfold chainState
  split
  · exact stream_eq _ step
  · exact selected_eq _ _ step

private def chainStart (os : List Nat) (sel : UInt8) (k : Value → Handler) : Handler :=
  if 0x31 ≤ sel ∧ sel ≤ 0x3f then
    decoded os.head? fun i => selected os (sel - 0x31) fun digits =>
      decoded digits[i]? fun digit => k [digit]
  else selected os sel k

private theorem chainStart_eq (os : List Nat) (sel : UInt8)
    {env : BVExpr.Assignment} {ctx : VM.Context}
    {k : Value → Handler} {g : Bytes → ReleaseMachine.Op Unit}
    (step : ∀ v, Correct env ctx (k v) (g (readValue env v))) :
    Correct env ctx (chainStart os sel k)
      (Extensions.chainStart os.head? sel >>= g) := by
  unfold chainStart Extensions.chainStart
  split
  · simp only [bind_assoc, pure_bind]
    refine decoded_eq _ fun i => selected_eq os _ fun digits => ?_
    rw [readValue, List.getElem?_map]
    cases digits[i]? with
    | none => intro args s t _; exact .none
    | some digit => exact step [digit]
  · exact selected_eq _ _ step

/-- Each WOTS opening is drawn at the encoded node width, including for a
zero-round chain. Resolve the indexed digit before popping vector elements. -/
def activeChain (os : List Nat) (dst : Nat) : Handler :=
  nextByte fun stateSel => nextByte fun startSel =>
  nextByte fun stop => nextByte fun packed =>
  let size := 1 + packed.toNat % 32
  chainState os stateSel size fun state => chainStart os startSel fun start =>
  ensure (start.length ≤ 8) <|
  segments os (chainBody dst state (number start) stop.toNat (1 + packed.toNat/32) size)

theorem activeChain_eq {env : BVExpr.Assignment} (host : ReleaseMachine.Host)
    (os : List Nat) (dst : Nat) (sha : host.context.sha256 = Hash.sha256) :
    Correct env host.context (activeChain os dst) (Extensions.chain host os.head? dst) := by
  simp only [activeChain, Extensions.chain, ReleaseMachine.withIndex, Bool.false_eq_true, ↓reduceIte]
  refine nextByte_eq fun stateSel => nextByte_eq fun startSel =>
    nextByte_eq fun stop => nextByte_eq fun packed =>
    chainState_eq os stateSel _ fun state => chainStart_eq os startSel fun start => ?_
  have len (v : Value) : (readValue env v).length = v.length := List.length_map _
  rw [len start]
  refine ensure_eq _ fun short => segments_eq os fun parts => ?_
  have flatLen : (parts.map (readValue env)).flatten.length = parts.flatten.length := by
    simp only [readValue, List.length_flatten, List.map_map, Function.comp_def, List.length_map]
  rw [flatLen, List.length_map, len state, ← index_eq env start short]
  have bound := packed.toNat_lt
  exact chainBody_eq sha dst state (number start) stop.toNat _ _ parts
    (by have := stop.toNat_lt; omega) (by omega) (by omega) (by omega)

end RegScript.NanoBase.Symbolic.Frame
