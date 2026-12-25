import WalkExecAllCounters

/-! The hash handlers load the two activity counters with LW and
  store them separately with SW. The stored words wrap independently.
  A chain records its full round count only after the callback or
  digest loop returns successfully. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier CSource.Charge

variable {v : Registers} {m a : RAM} {base work : Work} {calls : UInt32}
  {st : ReleaseMachine.State} {p n : Nat}

/-- Both old counters are read before either store. -/
def hashReceipt (v : Registers) (m : RAM) (n b : Nat) :=
  storeLE (storeLE m 4 (v 10+28) (addCounter m (v 10+28) n))
    4 (v 10+32) (addCounter m (v 10+32) b)

theorem addCounter.word (m : RAM) (p n : Nat) :
    rv.low (rv.plus (rv.signed 32 (readLE m 4 p)) n) = addCounter m p n := by
  rw [addCounter, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (read_fits m 4 p)]
  change ((sx 32 (readLE m 4 p) + n) % 2^64) % 2^32 =
    (readLE m 4 p + n % 2^32) % 2^32
  rw [Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 by decide), Nat.add_mod_mod]
  unfold sx
  split <;> omega

/-- PATH computes depth + leaf before adding the sign-extended word. -/
theorem addCounter.wordRight (m : RAM) (p n : Nat) :
    rv.low (rv.plus n (rv.signed 32 (readLE m 4 p))) = addCounter m p n := by
  rw [← addCounter.word]
  change (n + _) % 2^64 % 2^32 = (_ + n) % 2^64 % 2^32
  rw [Nat.add_comm]

theorem addCounter.accumulate (prior : readLE a 4 p = addCounter m p n) (more : Nat) :
    addCounter a p more = addCounter m p (n+more) := by
  have count : (readLE a 4 p).toUInt32 = (readLE m 4 p).toUInt32 + n.toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (read_fits a 4 p)]
    exact prior
  rw [addCounter, count, UInt32.add_assoc, addCounter,
    show (n+more).toUInt32 = n.toUInt32 + more.toUInt32 from UInt32.ofNat_add _ _]

/-- HASH rounds the length at +235 and CHAIN repeats the same calculation
    at +378. PATH rounds before the 1024-byte guard. -/
theorem hashReceipt.padding (room : n ≤ 4000000+80) :
    rv.right (rv.plus n 72) 6 = VM.blocks n := by
  rw [show rv.plus n 72 = n+72 from Nat.mod_eq_of_lt (by omega)]
  exact Nat.shiftRight_eq_div_pow _ _

theorem hashReceipt.chainBlocks {rounds : Nat} (room : n ≤ 1024) (limit : rounds ≤ 255) :
    rv.mul rounds (rv.right (rv.plus n 72) 6) = rounds * VM.blocks n := by
  rw [hashReceipt.padding (by omega)]
  have perRound : VM.blocks n ≤ 17 := by unfold VM.blocks; omega
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul limit perRound) (by decide))

theorem hashReceipt.pathCalls {depth leaf : Nat} (levels : depth ≤ 127) (flag : leaf ≤ 1) :
    rv.plus depth leaf = depth + leaf :=
  Nat.mod_eq_of_lt (by omega)

/-- The path total at +297 is spilled at +389 and reloaded at +508.
    The optional leaf uses a preimage one node shorter. -/
theorem hashReceipt.pathBlocks {depth leaf size : Nat} (fits : size ≤ n)
    (room : n ≤ 4000000+80) (levels : depth ≤ 127) (flag : leaf ≤ 1) :
    rv.plus (rv.mul (rv.right (rv.minus (rv.plus n 72) size) 6) leaf)
      (rv.mul (rv.right (rv.plus n 72) 6) depth) =
      depth * VM.blocks n + leaf * VM.blocks (n-size) := by
  have short : rv.minus (rv.plus n 72) size = rv.plus (n-size) 72 := by
    simp only [rv, add, sub]
    omega
  rw [short, hashReceipt.padding room, hashReceipt.padding (by omega)]
  have inner := Nat.mul_le_mul levels (show VM.blocks n ≤ 62502 by unfold VM.blocks; omega)
  have outer := Nat.mul_le_mul flag (show VM.blocks (n-size) ≤ 62502 by unfold VM.blocks; omega)
  change ((VM.blocks (n-size) * leaf) % 2^64 + (VM.blocks n * depth) % 2^64) % 2^64 = _
  rw [Nat.mul_comm _ leaf, Nat.mul_comm _ depth]
  omega

theorem hashReceipt.outside (v : Registers) (m : RAM) (n b i : Nat)
    (away : i < v 10+28 ∨ v 10+36 ≤ i) : hashReceipt v m n b i = m i := by
  rw [hashReceipt, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem hashReceipt.read (v : Registers) (m : RAM) (n b len p : Nat)
    (away : p+len ≤ v 10+28 ∨ v 10+36 ≤ p) :
    readLE (hashReceipt v m n b) len p = readLE m len p :=
  read_same _ _ (fun i lo hi => hashReceipt.outside _ _ _ _ i (by omega))

theorem hashReceipt.values (v : Registers) (m : RAM) (n b : Nat) :
    readLE (hashReceipt v m n b) 4 (v 10+28) = addCounter m (v 10+28) n ∧
    readLE (hashReceipt v m n b) 4 (v 10+32) = addCounter m (v 10+32) b := by
  unfold hashReceipt addCounter
  rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact ⟨read_store _ _ _ _ (UInt32.toNat_lt _), read_store _ _ _ _ (UInt32.toNat_lt _)⟩

theorem hashReceipt.machine {w : Registers} (same : w 10 = v 10) (m : RAM) (n b : Nat) :
    hashReceipt w m n b = hashReceipt v m n b := by
  unfold hashReceipt
  rw [same]

/-- A zero-round CHAIN branches directly to the writer at +331. -/
theorem hashReceipt.zero (v : Registers) (m : RAM) : hashReceipt v m 0 0 = m := by
  have unchanged (len p : Nat) : storeLE m len p (readLE m len p) = m := by
    induction len generalizing p with
    | zero => rfl
    | succ len ih =>
      have := (m p).toNat_lt
      funext i
      simp only [readLE, storeLE]
      split
      · subst i
        apply UInt8.toNat_inj.mp
        change ((m p).toNat + 256 * readLE m len (p+1)) % 256 = (m p).toNat
        omega
      rw [show ((m p).toNat + 256 * readLE m len (p+1)) / 256 = readLE m len (p+1) by omega, ih]
  rw [hashReceipt, addCounter.zero, addCounter.zero, unchanged, unchanged]

theorem ExecBudget.hashed (budget : ExecBudget v m work calls) (n b : Nat) :
    ExecBudget v (hashReceipt v m n b) work calls :=
  ⟨(hashReceipt.read _ _ _ _ _ _ (by omega)).trans budget.spent,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans budget.balance,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans budget.dispatched,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans budget.pool⟩

theorem ResultWords.hashed (old : ResultWords v m base st a) (n b : Nat) :
    ResultWords v m base
      {st with hashCalls := st.hashCalls+n, hashBlocks := st.hashBlocks+b}
      (hashReceipt v a n b) := by
  obtain ⟨count, blocks⟩ := hashReceipt.values v a n b
  exact ⟨(hashReceipt.read _ _ _ _ _ _ (by omega)).trans old.spent,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans old.remaining,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans old.dispatched,
    count.trans (addCounter.accumulate old.hashCalls n),
    blocks.trans (addCounter.accumulate old.hashBlocks b)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
