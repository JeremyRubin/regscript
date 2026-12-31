import ExecTapRoot

/-! The bank row is trimmed only after the entire fold. Draining the ring resets its physical head to zero. Counters use the linked independent 32-bit additions. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}
  {row storage offset : Nat}
  {d : Ring}
  {id banks : Nat} {b : ReleaseDirectory.Bank}

open CSource.Charge WalkBatch WalkBatch.Preflight
variable {work : Work}

def newHead (idx depth count : Nat) := if depth = count then 0 else idx

def trimmed (m : RAM) (row idx depth count : Nat) :=
  storeLE (storeLE m 4 (row+8) (newHead idx depth count)) 4 (row+12) (count-depth)

def published (v : Registers) (m : RAM) (row idx depth count : Nat) :=
  hashReceipt v (trimmed m row idx depth count) depth (3*depth)

theorem trimmed.keep (free : i < row+8 ∨ row+16 ≤ i) :
    trimmed m row idx depth count i = m i := by
  unfold trimmed
  iterate 2 rw [store_outside _ _ _ _ _ (by omega)]

theorem published.keep (ring : i < row+8 ∨ row+16 ≤ i)
    (meter : i < v 10+28 ∨ v 10+36 ≤ i) :
    published v m row idx depth count i = m i :=
  (hashReceipt.outside _ _ _ _ _ meter).trans (trimmed.keep ring)

theorem published.fields (below : row+16 ≤ v 10)
    (cursor : idx < 520000) (small : count ≤ 520000) :
    readLE (published v m row idx depth count) 4 (row+8) = newHead idx depth count ∧
    readLE (published v m row idx depth count) 4 (row+12) = count-depth := by
  have bound : newHead idx depth count < 2^32 := by unfold newHead; split <;> omega
  unfold published trimmed
  rw [hashReceipt.read _ _ _ _ _ _ (by omega), hashReceipt.read _ _ _ _ _ _ (by omega),
    Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
  exact ⟨read_store _ _ _ _ bound,read_store _ _ _ _ (by omega)⟩

private theorem storeByte (n p x : Nat) (same : a i = m i) :
    storeLE a n p x i = storeLE m n p x i := by
  induction n generalizing p x with
  | zero => exact same
  | succ n ih =>
    simp only [storeLE,ih]

theorem published.agrees (below : row+16 ≤ v 10)
    (top : base v+168 ≤ v 10) (same : Scratch (base v) a m)
    (stack : i < base v-720 ∨ base v+168 ≤ i)
    (ring : i < row+8 ∨ row+16 ≤ i) :
    published v a row idx depth count i = hashReceipt v m depth (3*depth) i := by
  have eq (p : Nat) (lo : v 10 ≤ p) (n : Nat) :
      addCounter (trimmed a row idx depth count) p n = addCounter m p n := by
    have read : readLE (trimmed a row idx depth count) 4 p = readLE m 4 p :=
      read_same _ _ (fun j low hi => (trimmed.keep (by omega)).trans (same j (by omega)))
    unfold addCounter
    rw [read]
  unfold published hashReceipt
  rw [eq _ (by omega),eq _ (by omega)]
  exact storeByte _ _ _ (storeByte _ _ _ ((trimmed.keep ring).trans (same i stack)))

theorem selected (small : idx < 520000) (bound : count ≤ 520000) :
    rv.low (rv.mask (rv.plus (rv.ltU (rv.xor count depth) 1) (2^64-1)) idx) =
      newHead idx depth count ∧ rv.low (count-depth) = count-depth := by
  rw [Tap.select (by omega)]
  unfold newHead
  simp only [rv]
  split <;> split <;> omega

theorem blocks (short : depth ≤ 128) : rv.plus (rv.left depth 1) depth = 3*depth := by
  simp only [rv,add,slli,Nat.shiftLeft_eq]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
