import RegScript.CSource.Physical.Pair
import RegScript.CSource.Physical.Lowering

namespace RegScript.CSource.Physical
open VM

namespace Compare

variable {ctx : Invocation}

private def beforeByte {next : UInt8 → ReleaseMachine.Op Bytes}
    (read : ∀ i, {r : Action ctx (next i) // Preserves r.run ∧ Bounded r}) :
    {r : Action ctx (ReleaseMachine.codeByte >>= next) // Preserves r.run ∧ Bounded r} := by
  refine ⟨bindAction codeByte (fun i => (read i).val),
    preserves_bind preserves_byte (fun i => (read i).property.1),?_⟩
  intro m t v hit
  obtain ⟨⟨i,u⟩,_,got⟩ := Option.bind_eq_some_iff.mp hit
  exact (read i).property.2 got

private def inlineBytes (len : Nat) (bound : len ≤ 255) :
    {r : Action ctx (ReleaseMachine.takeCode len) // Preserves r.run ∧ Bounded r} := by
  refine ⟨takeCode _,?_,?_⟩
  · intro m v t hit
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact ⟨rfl,rfl⟩
  · intro m t v hit
    simp only [takeCode,ReleaseReaders.payload_eq,Wire.span] at hit
    split at hit
    · rename_i size
      cases hit
      change (m.code.take len).length ≤ 520
      rw [size]
      omega
    · cases hit

private def selected (ord : Option Nat) (sel : UInt8) :
    {r : Action ctx (ReleaseMachine.source ord sel) // Preserves r.run ∧ Bounded r} := by
  refine ⟨source ord sel,(select ord sel).preserves_load,?_⟩
  intro m t v hit
  have ok := (source ord sel).correct m
  rw [hit,Option.map_some] at ok
  exact source_value_size _ ok.symm

def right (ord : Option Nat) : ReleaseMachine.Op Bytes := do
  let sel ← ReleaseMachine.codeByte
  if sel = 255 then
    let n ← ReleaseMachine.codeByte
    if n.toNat < 127 then failure else ReleaseMachine.takeCode n.toNat
  else if sel.toNat ≥ 128 then ReleaseMachine.takeCode (sel.toNat - 128)
  else ReleaseMachine.source ord sel

/-- Only escaped literals read a length byte. All three paths preserve
the backing storage of the left operand. -/
def readRight (ord : Option Nat) :
    {r : Action ctx (right ord) // Preserves r.run ∧ Bounded r} := by
  unfold right
  apply beforeByte
  intro sel
  by_cases immediate : sel = 255
  · rw [if_pos immediate]
    apply beforeByte
    intro n
    by_cases short : n.toNat < 127
    · rw [if_pos short]
      refine ⟨failAction, ?_, ?_⟩
      · intro m v t hit
        cases hit
      · intro m t v hit
        cases hit
    · rw [if_neg short]
      exact inlineBytes n.toNat (by have := n.toNat_lt; omega)
  · rw [if_neg immediate]
    by_cases high : sel.toNat ≥ 128
    · rw [if_pos high]
      exact inlineBytes _ (by have := sel.toNat_lt; omega)
    · rw [if_neg high]
      exact selected ord sel

theorem price {a b : Nat} (ha : a ≤ 520) (hb : b ≤ 520) :
    Charge.spanUnits .word64 (max a b) VerifyEqual.program.width = VerifyEqual.cost a b := by
  rw [VerifyEqual.cost_eq,VerifyEqual.width]
  exact Charge.spanUnits_eq _ _ (by omega)

def operation (ord : Option Nat) (dst : Nat) : ReleaseMachine.Op Unit := do
  let a ← ReleaseMachine.source ord dst.toUInt8
  let b ← right ord
  ReleaseMachine.debit (VerifyEqual.cost a.length b.length)
  guard (VerifyEqual.equalBytes a b)

theorem operation_eq (ord : Option Nat) (dst : Nat) :
    operation ord dst = ReleaseMachine.verifyEqual true ord dst := by
  unfold operation right ReleaseMachine.verifyEqual
  normalizeOpcode
  simp only [bind_assoc]
  apply bind_same; intro a
  apply bind_same; intro sel
  by_cases escape : sel = 255 <;> by_cases high : sel.toNat ≥ 128 <;>
    simp only [escape,high,if_true,if_false,bind_assoc]
  all_goals apply bind_same; intro n; split <;> rfl

def run (ord : Option Nat) (dst : Nat) : Action ctx (operation ord dst) := by
  unfold operation
  apply withInputs (select ord dst.toUInt8) (readRight ord).val (readRight ord).property.1
    (selected ord dst.toUInt8).property.2 (readRight ord).property.2
  intro a b ha hb
  rw [← price ha hb]
  exact bindAction (debit _) fun _ => guardAction _

end Compare

def verifyEqual (ord : Option Nat) (dst : Nat) : Action ctx (ReleaseMachine.verifyEqual true ord dst) := by
  rw [← Compare.operation_eq]
  exact Compare.run ord dst

end RegScript.CSource.Physical
