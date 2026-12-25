import Link.Image

/-! Data loads require a mapped range of the linked bytes. Instruction
fetch alone gives no information about a jump-table entry in RAM. -/
namespace RegScript.RV64.SailProof.Link

def dataBytes (data : List Nat) : RAM :=
  fun i => (data[i]?.getD 0).toUInt8

structure Rodata (domain : Nat → Prop) (base : Nat) (data : List Nat) (m : RAM) : Prop where
  mapped : Mapped domain data.length base
  bytes : ∀ i, i < data.length → m (base + i) = dataBytes data i

theorem Rodata.load {domain : Nat → Prop} {base offset n : Nat} {data : List Nat} {m : RAM}
    (h : Rodata domain base data m) (within : offset+n ≤ data.length) :
    Mapped domain n (base+offset) ∧ readLE m n (base+offset) = readLE (dataBytes data) n offset := by
  refine ⟨fun i lo hi => h.mapped i (by omega) (by omega), ?_⟩
  induction n generalizing offset with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, h.bytes _ (by omega), Nat.add_assoc, ih (by omega)]

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
