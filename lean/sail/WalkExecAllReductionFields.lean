import WalkExecAllReductionModel
import WalkExecAllBaseOperand
import ExecReductionRead
import ExecReductionLoopSites

/-! The scanner excludes reserved modes. Reading a pivot starts with
  a cleared right descriptor in the base frame. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {l r flags : UInt8} {total p i : Nat} {ys : Bytes}

open ReleaseReduction

theorem reductionFields (initial : BaseOperands b args rest) (family : b.toNat/16 = 10) :
    ∃ x y extra l r flags ok, args = x::y::extra ∧
      BaseOp.ReductionEncoding x y extra l r flags ok ∧ flags.toNat / 8 % 16 < 6 := by
  have hit : reductionFrame (args++rest) = some (.op args rest) := by
    cases initial with
    | shared fam _ => unfold sharedFamily at fam; omega
    | reduction _ read => exact read
    | _ => omega
  unfold reductionFrame at hit
  split at hit
  · rename_i high
    obtain ⟨x, y, rfl⟩ : ∃ x y, args = [x, y] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two args (fixedWidth hit)⟩
    refine ⟨x, y, [], _, _, _, _, rfl, .short high, ?_⟩
    simp only [UInt8.toNat_mod, UInt8.reduceToNat]
    omega
  rename_i low
  have size := ReleaseReductionFields.width hit
  match args with
  | [l,r,flags] =>
    refine ⟨l,r,[flags],_,_,_,_,rfl,.long flags low,?_⟩
    simp only [List.cons_append, List.nil_append, ReleaseReductionFields.frame] at hit
    split at hit
    · assumption
    cases hit
  | [] | [_] | [_,_] | _::_::_::_::_ =>
    simp only [List.length_cons, List.length_nil] at size
    omega

theorem reductionMode {n : Nat} (ok : n < 6) :
    ∃ mode, ReleaseReduction.decode n = some mode ∧
      BaseOp.reductionOffset n = BaseOp.ReductionLoop.entry mode := by
  rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_, rfl, rfl⟩

theorem reductionOutput.mismatch (vector : ¬flags.toNat < 128) (bad : ys.length ≠ xs.length) :
    reductionOutput r flags xs ys = none := by
  unfold reductionOutput
  cases ReleaseReduction.decode (flags.toNat / 8 % 16) with
  | none => rfl
  | some mode => simp [vector, reduce, bad, guard, failure, bind]

theorem reductionRAM.zero :
    readLE (reductionRAM t m) 8 (BaseOp.base t+1560) = 0 := by
  unfold reductionRAM
  refine (read_same (other := storeLE m 8 (BaseOp.base t+1560) 0) 8 (BaseOp.base t+1560) ?_).trans
    (read_store m 8 (BaseOp.base t+1560) 0 (by decide))
  intro i _ hi
  exact store_outside _ _ _ _ _ (by omega)

theorem BaseEntry.reductionInput
    (initial : BaseEntry e sites.base k pos b args rest s w t q m work calls)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width) :
    OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) (pos+1+(args++rest).length)
      (reductionRAM t m) (args++rest) := by
  obtain ⟨_, above, _, apart⟩ := initial.readerSpace entry space
  have := initial.active.stack.top
  exact initial.input.keep (fun i live => reductionRAM.keep (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
