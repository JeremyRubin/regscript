import InputDecision

/-! Each span contributes its wire length and CompactSize prefix to the
  witness total. The pooled program uses the transmitted length here. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def itemSize (n : Nat) := n + if n < 253 then 1 else if n ≤ 65535 then 3 else 5

theorem itemSize.bounds (n : Nat) : n < itemSize n ∧ itemSize n ≤ n+5 := by
  unfold itemSize
  split
  · omega
  split <;> omega

/-- One C span in the input array. Only nonempty items need a pointer. -/
structure WitnessItem (domain : Nat → Prop) (m : RAM) (slot ptr len : Nat) : Prop where
  mapped : Mapped domain 16 slot
  room : slot+16 ≤ 2^64
  data : readLE m 8 slot = ptr
  length : readLE m 8 (slot+8) = len
  live : len ≠ 0 → ptr ≠ 0

theorem WitnessItem.keep {domain : Nat → Prop} {m a : RAM} {slot ptr len : Nat}
    (item : WitnessItem domain m slot ptr len)
    (same : ∀ k, slot ≤ k → k < slot+16 → a k = m k) :
    WitnessItem domain a slot ptr len :=
  { item with
    data := (read_same 8 slot (fun k lo hi => same k lo (by omega))).trans item.data
    length := (read_same 8 (slot+8) (fun k lo hi => same k (by omega) (by omega))).trans item.length }

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
