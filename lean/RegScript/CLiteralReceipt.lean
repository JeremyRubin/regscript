import RegScript.HostLeaf
import RegScript.Obligations

namespace RegScript.Native.LiteralReceipt
open VM Wire Proof

def prefixBytes : Bytes := [0x00, 2, 0xc0, 0xff, 2]

def program (x y : UInt8) : Bytes := prefixBytes ++ [x, y]

private theorem scanned (x y : UInt8) :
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

/-- Positive-depth receipt oracle linked into the verification condition
for the handwritten C verifier. Zero denotes rejection. -/
@[export regscript_literal_remaining]
def receipt (x y a b : UInt8) : UInt32 :=
  if a == x && b == y then 614 else 0

def siblings : Bytes := List.replicate 32 0

/-- Authenticate the seven-byte template on the depth-one path used by the
C fixture. The public host funds the exact two-byte witness with 617 units. -/
theorem checkInput_eq (tx : Host.Tx) (idx : UInt32) (input : Host.Input) (x y a b : UInt8)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hc : input.spent.script = [0x52, 0x20] ++ Host.merkleRoot Hash.sha256 siblings
      (Host.leafHash Hash.sha256 (program x y))) :
    Host.checkInput tx idx (Host.leafWitness (program x y) [a,b] siblings none) =
      if receipt x y a b = 0 then none else some (.register (.normal (receipt x y a b).toNat)) := by
  rw [Host.checkInput_eq_leaf tx idx input (program x y) [a,b] siblings none hi (by decide) hc]
  let ctx := Host.leafContext tx input idx (program x y) none
  change (evalLeaf ctx (program x y) [a,b] 617).map Host.Result.register = _
  by_cases matchBytes : a = x ∧ b = y
  · obtain ⟨rfl, rfl⟩ := matchBytes
    rw [(leaf_iff ctx a b [a,b] 617 614).mpr ⟨rfl, rfl⟩]
    simp [receipt]
  · have wrong : receipt x y a b = 0 := by simpa [receipt] using matchBytes
    rw [if_pos wrong]
    cases h : evalLeaf ctx (program x y) [a,b] 617 with
    | none => rfl
    | some result =>
      cases result with
      | marker => exact (evalLeaf_ne_marker_of_program ctx [a,b] 617 (scanned x y) h).elim
      | normal left =>
        have bytes := ((leaf_iff ctx x y [a,b] 617 left).mp h).1
        exact (matchBytes (by simpa using bytes)).elim

end RegScript.Native.LiteralReceipt
