import RegScript.HostLeaf
import RegScript.Obligations

namespace RegScript.Native.LiteralReceipt
open VM Wire Proof

def prefixBytes : Bytes := [0x00, 2, 0xc0, 0xff, 2]

def program (x y : UInt8) : Bytes := prefixBytes ++ [x, y]

theorem scanned (x y : UInt8) :
    scan (program x y) = .program [.op 0 0 [2], .op 2 0xc0 [0xff, 2, x, y]] := rfl

/-- A two-byte literal leaves precisely one satisfying witness and costs
three work units, including the comparison, on every starting budget. -/
theorem leaf_iff (ctx : Context) (x y : UInt8) (stream : Bytes) (work remaining : Nat) :
    evalLeaf ctx (program x y) stream work = some (.normal remaining) ↔
      stream = [x, y] ∧ work = remaining + 3 := by
  refine (leafVC_iff ctx _ stream work (· = some (.normal remaining))).symm.trans ?_
  rw [leafVC, scanned]
  cases stream with
  | nil => simp (config := {decide := true}) [codeVC, instrVC, observe_debit, base,
      Machine.read, observe_bind, observe_guarded, observe_guard, observe.eq_2]
  | cons a tail =>
    cases tail with
    | nil => simp (config := {decide := true}) [codeVC, instrVC, observe_debit, base,
        Machine.read, observe_bind, observe_guarded, observe_guard, observe.eq_2]
    | cons b rest =>
      simp (config := {decide := true}) [codeVC, instrVC, observe_bind, observe_debit,
        observe_guarded, observe_guard, observe.eq_2, base, Machine.read, Machine.write,
        Machine.source, finish, units, Nat.sub_sub]
      grind

/-- Public receipt oracle for the handwritten verifier at depths zero and one.
The additional sibling contributes 128 work units of witness funding. -/
@[export regscript_literal_remaining]
def receipt (len : UInt64) (x y a b : UInt8) (depthOne : Bool) : UInt32 :=
  if len == 2 && a == x && b == y then (if depthOne then 837 else 709) else 0

def siblings : Bytes := List.replicate 32 0

/-- Authenticate the seven-byte template for any representable stream length.
The scalar oracle needs the two witness bytes only when the length is two. -/
theorem checkInput_eq (tx : Host.Tx) (idx : UInt32) (input : Host.Input)
    (x y a b : UInt8) (stream : Bytes) (len : UInt64) (depthOne : Bool)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hc : input.spent.script = [0x52, 0x20] ++ Host.merkleRoot Hash.sha256 (if depthOne then siblings else [])
      (Host.leafHash Hash.sha256 (program x y)))
    (hl : len.toNat = stream.length) (hb : len = 2 → stream = [a,b]) :
    Host.checkInput tx idx (Host.leafWitness (program x y) stream (if depthOne then siblings else []) none) =
      if receipt len x y a b depthOne = 0 then none
      else some (.normal (receipt len x y a b depthOne).toNat) := by
  rw [Host.checkInput_eq_leaf tx idx input (program x y) stream (if depthOne then siblings else [])
    none hi (by cases depthOne <;> decide) hc]
  let ctx := Host.leafContext tx input idx (program x y) none
  by_cases matchWitness : len = 2 ∧ a = x ∧ b = y
  · obtain ⟨rfl, rfl, rfl⟩ := matchWitness
    obtain rfl := hb rfl
    simp only [receipt, BEq.rfl, Bool.and_self, ↓reduceIte]
    cases depthOne
    · change evalLeaf ctx (program a b) [a,b] 712 = some (.normal 709)
      exact (leaf_iff ..).mpr ⟨rfl, rfl⟩
    · change evalLeaf ctx (program a b) [a,b] 840 = some (.normal 837)
      exact (leaf_iff ..).mpr ⟨rfl, rfl⟩
  · have wrong : receipt len x y a b depthOne = 0 := by
      cases depthOne <;> simpa [receipt, and_assoc] using matchWitness
    rw [if_pos wrong]
    by_cases cap : Host.witnessSize (Host.leafWitness (program x y) stream
        (if depthOne then siblings else []) none) ≤ 4000000
    · rw [if_pos cap]
      cases h : evalLeaf _ _ _ _ with
      | none => rfl
      | some result =>
        cases result with
        | marker => exact (evalLeaf_ne_marker_of_program _ _ _ (scanned x y) h).elim
        | normal left =>
          have bytes := ((leaf_iff _ x y _ _ left).mp h).1
          have eqLen : len = 2 := by
            apply UInt64.toNat_inj.mp
            simpa [bytes] using hl
          have ab := (hb eqLen).symm.trans bytes
          exact (matchWitness ⟨eqLen, by simpa using ab⟩).elim
    · rw [if_neg cap]

end RegScript.Native.LiteralReceipt
