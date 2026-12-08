import RegScript.Obligations

namespace RegScript.Examples
open VM Proof Wire

/-- REPEAT twice: read one byte and compare it with the current loop ordinal. -/
def ordinals : Bytes := [0x50, 2, 4, 0x00, 1, 0xc0, 0x30]

private theorem scan_ordinals : scan ordinals = .program
    [.loop 2 4 [.op 3 0 [1], .op 5 0xc0 [0x30]]] := rfl

/-- A policy for hand-written bytes, over every stream, context, and budget.
No cryptographic assumption or witness-shape precondition is needed. -/
theorem ordinals_iff (ctx : Context) (stream : Bytes) (budget rem : Nat) :
    evalLeaf ctx ordinals stream budget = some (.normal rem) ↔
      stream = [0,1] ∧ budget = rem + 8 := by
  refine (leafVC_iff ctx ordinals stream budget (· = some (.normal rem))).symm.trans ?_
  rw [leafVC, scan_ordinals]
  simp (config := {decide := true}) [codeVC, instrVC,
    show (2 : UInt8).toNat = 2 from rfl, show List.range 2 = [0,1] from rfl,
    observe_bind, observe_debit, observe_guarded, observe_guard,
    observe.eq_2, base, Machine.read, Machine.write, Machine.source, finish, units]
  cases stream with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest =>
      simp [Nat.sub_sub]
      grind

end RegScript.Examples
