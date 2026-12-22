import RegScript.CCrypto
import RegScript.HostLeaf
import RegScript.Obligations

namespace RegScript.Native.SighashReceipt
open VM Wire Proof

def prefixBytes (flag : UInt8) : Bytes := [0xd0, flag, 0xc0, 0xff, 32]
def program (flag : UInt8) (literal : Bytes) := prefixBytes flag ++ literal
def siblings : Bytes := List.replicate 32 0
def spent := 31
def remaining (depthOne : Bool) : Nat := if depthOne then 921 else 793

theorem scan_program (flag : UInt8) (literal : Bytes) (width : literal.length = 32) :
    scan (program flag literal) = .program [.op 0 0xd0 [flag], .op 2 0xc0 (0xff :: 32 :: literal)] := by
  have lit : frame 0xc0 (0xff :: 32 :: literal) = some (.op (0xff :: 32 :: literal) []) := by
    change fixed 34 (0xff :: 32 :: literal) = _
    have len : (0xff :: 32 :: literal).length = 34 := by simp [width]
    simp [fixed, span, ← len]
  change scanRange (literal.length + 4) 2 0 0 (0xc0 :: 0xff :: 32 :: literal) [.op 0 0xd0 [flag]] = _
  rw [scanRange, lit]
  rfl

/-- The constant embedded in the witness program pins the 32 bytes returned
for either position mode. Register operands fail on the empty initial file. -/
theorem leaf_iff (ctx : Context) (flag : UInt8) (literal stream : Bytes)
    (width : literal.length = 32) (budget left : Nat) :
    evalLeaf ctx (program flag literal) stream budget = some (.normal left) ↔
      CCrypto.sighashSlot (flag &&& 0xbf) < 7 ∧
      ctx.sighash (codePosition 0 flag) (flag &&& 0xbf) = some literal ∧
      stream = [] ∧ budget = left + spent := by
  refine (leafVC_iff ctx _ stream budget (· = some (.normal left))).symm.trans ?_
  rw [leafVC, scan_program flag literal width]
  have valid : ∀ t : UInt8, (CCrypto.sighashSlot t < 7) ↔
      t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 129 ∨ t = 130 ∨ t = 131 := by
    intro t
    have h := congrArg (· = true) (CCrypto.sighashSlot_valid t)
    simpa only [decide_eq_true_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
      or_false] using Iff.of_eq h.symm
  simp only [codeVC, instrVC, reduceCtorEq]
  by_cases reg : 16 ≤ (flag &&& 191).toNat ∧ (flag &&& 191).toNat < 31
  · have bad : ¬ CCrypto.sighashSlot (flag &&& 191) < 7 := by
      rw [valid]
      generalize (flag &&& 191) = v at *
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> contradiction
    simp only [UInt8.toNat_and, UInt8.reduceToNat] at reg
    simp [observe_bind, observe_debit, observe.eq_1, base, hashType, reg, bad]
  simp only [UInt8.toNat_and, UInt8.reduceToNat] at reg
  simp [instrVC, observe_bind, observe_debit, observe_guard, observe.eq_2,
    base, hashType, reg, Machine.write, Machine.source, finish, width, units, spent, valid]
  cases host : ctx.sighash (codePosition 0 flag) (flag &&& 191) with
  | none => simp [observe]
  | some bytes =>
    simp [observe]
    by_cases good : bytes.length = 32 <;> simp [good] <;> grind

private theorem exact_leaf (ctx : Context) (flag : UInt8) (literal : Bytes) (width : literal.length = 32)
    (left : Nat) :
    evalLeaf ctx (program flag literal) [] (left + spent) =
      if CCrypto.sighashSlot (flag &&& 0xbf) < 7 ∧
      ctx.sighash (codePosition 0 flag) (flag &&& 0xbf) = some literal then
        some (.normal left) else none := by
  by_cases ok : CCrypto.sighashSlot (flag &&& 0xbf) < 7 ∧
      ctx.sighash (codePosition 0 flag) (flag &&& 0xbf) = some literal
  · rw [if_pos ok]
    exact (leaf_iff ctx flag literal [] width _ left).mpr ⟨ok.1, ok.2, rfl, rfl⟩
  · rw [if_neg ok]
    cases ran : evalLeaf ctx (program flag literal) [] (left + spent) with
    | none => rfl
    | some result =>
      cases result with
      | marker => exact (evalLeaf_ne_marker_of_program ctx [] _ (scan_program flag literal width) ran).elim
      | normal n =>
        have matchBytes := (leaf_iff ctx flag literal [] width _ n).mp ran
        exact (ok ⟨matchBytes.1, matchBytes.2.1⟩).elim

private theorem envelope_size (flag : UInt8) (literal : Bytes) (width : literal.length = 32)
    (depthOne : Bool) :
    Host.witnessSize (Host.leafWitness (program flag literal) [] (if depthOne then siblings else []) none) =
      (if depthOne then 74 else 42) := by
  have len : (program flag literal).length = 37 := by simp [program, prefixBytes, width]
  cases depthOne
  · change 1 + (1 + ((Host.compact (program flag literal).length).length + (program flag literal).length + 2)) = 42
    rw [len]
    decide
  · change 1 + (1 + ((Host.compact (program flag literal).length).length + (program flag literal).length + 34)) = 74
    rw [len]
    decide

/-- Depth zero and depth one both execute the SIGHASH check. The extra
sibling funds 128 additional work units. -/
theorem checkInput_eq (tx : Host.Tx) (idx : UInt32) (input : Host.Input) (flag : UInt8)
    (literal : Bytes) (width : literal.length = 32) (depthOne : Bool)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hc : input.spent.script = [0x52,0x20] ++ Host.merkleRoot Hash.sha256 (if depthOne then siblings else [])
      (Host.leafHash Hash.sha256 (program flag literal))) :
    let ctx := Host.leafContext tx input idx (program flag literal) none
    Host.checkInput tx idx (Host.leafWitness (program flag literal) [] (if depthOne then siblings else []) none) =
      if CCrypto.sighashSlot (flag &&& 0xbf) < 7 ∧
      ctx.sighash (codePosition 0 flag) (flag &&& 0xbf) = some literal then
        some (.normal (remaining depthOne)) else none := by
  dsimp only
  rw [Host.checkInput_eq_leaf tx idx input _ [] _ none hi (by cases depthOne <;> decide) hc,
    envelope_size flag literal width depthOne]
  cases depthOne <;> exact exact_leaf _ flag literal width _

end RegScript.Native.SighashReceipt
