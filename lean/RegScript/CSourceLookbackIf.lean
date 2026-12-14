import RegScript.CSourceLookbackScanHeader
import RegScript.CSourceLookbackRepeat

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

structure BranchWindow where
  pos : Nat
  limit : Nat
  frame : WideFrame

/-- The non-scanning arm of `enter_branch` checks both ranges before
selecting one of them. A following step resumes at the common end. -/
def enterIf (source : UInt8 → Option Bytes) (selector : UInt8)
    (start limit yes no : Nat) : Option BranchWindow := do
  if limit - start < yes then none else
    let split := (start + yes).toUInt32
    if limit - split.toNat < no then none else
      let resume := (split.toNat + no).toUInt32
      let frame : WideFrame := ⟨limit.toUInt32, resume, 0, 0, 0⟩
      match ← source selector with
      | [1] => pure ⟨start, split.toNat, frame⟩
      | [] => pure ⟨split.toNat, resume.toNat, frame⟩
      | _ => none

theorem enter_if_exact (source : UInt8 → Option Bytes) (selector : UInt8)
    (start limit yes no : Nat) (inside : start ≤ limit) (cap : limit ≤ 4000000) :
    enterIf source selector start limit yes no = (do
      if start + yes + no ≤ limit then
        let split := start + yes
        let resume := split + no
        let frame : WideFrame := ⟨limit.toUInt32, resume.toUInt32, 0, 0, 0⟩
        match ← source selector with
        | [1] => pure ⟨start, split, frame⟩
        | [] => pure ⟨split, resume, frame⟩
        | _ => none
      else none) := by
  unfold enterIf
  by_cases head : start + yes ≤ limit
  · have split : ((start + yes).toUInt32).toNat = start + yes :=
      UInt32.toNat_ofNat_of_lt' (by change start + yes < 2^32; omega)
    rw [if_neg (by omega)]
    dsimp only
    rw [split]
    by_cases tail : start + yes + no ≤ limit
    · rw [if_neg (by omega), if_pos tail,
        UInt32.toNat_ofNat_of_lt' (by change start + yes + no < 2^32; omega)]
    · rw [if_pos (by omega), if_neg tail]
  · rw [if_pos (by omega), if_neg (by omega)]

def ifOperandRead (ifs : Nat) : ScanRead (UInt8 × Nat × Nat) := do
  let kind ← byteRead
  if kind.toNat = ifKind ∧ ifs < 32 then ifOperands fun s a b => (s, a, b) else .reject

/-- Entry from the execution header dispatch for a preflight-permitted
IF. The only materialized reads here are the opcode, kind, selector,
and the two CompactSize fields. -/
def ifEntry (tariff : Nat → Option FrameTariff) (program : Bytes) (width pos limit ifs cursor : Nat)
    (source : UInt8 → Option Bytes) (state : ReadMeter) : Option (BranchWindow × ReadMeter) := do
  let (opcode, next, afterHeader) ← byteRead.framed tariff program width limit false ⟨pos, cursor⟩ state
  if opcode ≠ 0xb0 then none else
    let paid ← runMeter tariff [.vm 1] afterHeader
    let ((selector, yes, no), after, ready) ←
      (ifOperandRead ifs).framed tariff program width limit false next paid
    let branch ← enterIf source selector after.pos limit yes no
    pure (branch, ready)

/-- Compose the exact operand trace with the enclosing range and selected
branch. Execution enters only that branch, with no frame loads from the
skipped body at entry. -/
theorem if_entry_trace (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos limit ifs cursor : Nat) (source : UInt8 → Option Bytes) (state : ReadMeter)
    (minimum : 520 ≤ width) (inside : pos ≤ limit) (bound : limit ≤ program.length) :
    ifEntry tariff program width pos limit ifs cursor source state = (do
      let (opcode, next, before) ← byteRead.trace program width limit false ⟨pos, cursor⟩
      if opcode ≠ 0xb0 then none else
        let ((selector, yes, no), after, operands) ← (ifOperandRead ifs).trace program width limit false next
        let ready ← runMeter tariff (before ++ [.vm 1] ++ operands) state
        let branch ← enterIf source selector after.pos limit yes no
        pure (branch, ready)) := by
  unfold ifEntry
  rw [ScanRead.framed_eq_trace tariff program width limit false byteRead _ state minimum bound inside]
  cases head : byteRead.trace program width limit false ⟨pos, cursor⟩ with
  | none => rfl
  | some result =>
    obtain ⟨opcode, next, before⟩ := result
    have nextWithin := (ScanRead.trace_bounds program width limit false byteRead _ inside head).2
    simp only [Bind.bind, Option.bind_some]
    by_cases routed : opcode = 0xb0
    · have valid : ¬opcode ≠ 0xb0 := fun h => h routed
      rw [if_neg valid]
      cases fields : (ifOperandRead ifs).trace program width limit false next with
      | none =>
        cases runMeter tariff before state with
        | none => rfl
        | some first =>
          simp only [Option.bind_some, pure, if_neg valid]
          cases runMeter tariff [.vm 1] first with
          | none => rfl
          | some paid =>
            simp only [Option.bind_some]
            rw [ScanRead.framed_eq_trace tariff program width limit false (ifOperandRead ifs) next
              paid minimum bound nextWithin, fields]
            rfl
      | some result =>
        obtain ⟨⟨selector, yes, no⟩, after, operands⟩ := result
        simp only [Option.bind_some, runMeter_append, Option.bind_assoc]
        cases runMeter tariff before state with
        | none => rfl
        | some first =>
          simp only [Bind.bind, Option.bind_some, pure, if_neg valid]
          cases runMeter tariff [.vm 1] first with
          | none => rfl
          | some paid =>
            simp only [Option.bind_some]
            rw [ScanRead.framed_eq_trace tariff program width limit false (ifOperandRead ifs) next
              paid minimum bound nextWithin, fields]
            simp only [Bind.bind, Option.bind_some]
            cases runMeter tariff operands paid <;> rfl
    · rw [if_pos routed]
      cases runMeter tariff before state <;> simp [routed, Option.bind]

end RegScript.CSource.Lookback
