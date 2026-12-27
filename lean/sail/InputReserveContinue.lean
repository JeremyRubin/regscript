import InputReserveRun
import InputReserveReturn

/-! A rejected standalone reservation goes straight back to the caller.
  Payment restores the saved input size and loads ticks for the shared debit. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 180000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

open WalkBatch.Preflight

variable {env p slots width wire stream : Nat}

def Rejected (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM) (base pc : Nat) :=
  ∃ fuel t a, Preserved r t ∧ t 10 = 0 ∧ Link.AtPC text domain s fuel pc t a ∧
    (∀ k, (k < base-160 ∨ base+464 ≤ k) → a k = m k)

theorem Rejected.keep (no : Rejected domain s r a base pc)
    (same : FrameWrites base a m) : Rejected domain s r m base pc := by
  obtain ⟨n, t, z, live, zero, run, untouched⟩ := no
  exact ⟨n, t, z, live, zero, run, fun k away => (untouched k away).trans (same k (by omega))⟩

/-- The reserve helper can touch its own frame, the reserve arguments
    and the two balance words. The rest of the machine stays live. -/
def Writes (base : Nat) (a m : RAM) :=
  ∀ k, (k < base-160 ∨ base ≤ k) → (k < base+24 ∨ base+32 ≤ k) → (k < base+56 ∨ base+80 ≤ k) →
    (k < base+100 ∨ base+104 ≤ k) → a k = m k

def Prepared (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
    (base pc p wire len bytes cost : Nat) :=
  ∃ k t a, Link.AtPC text domain s k (inputBase+184) t a ∧
    Stack domain base (standaloneArgs r) pc a ∧ Fixed base (standaloneArgs r) t ∧
    t 10 = rv.signed 32 (4*cost).toUInt32.toNat ∧
    SetupFields a base p wire len bytes ∧ Writes base a m

theorem Returned.denied
    (ret : Returned domain s w m (base-160) base none)
    (stack : Stack domain base (standaloneArgs r) pc m)
    (held : Fixed base (standaloneArgs r) w) :
    Rejected domain s r m base pc := by
  obtain ⟨_, t, a, keep, bit, hit, same⟩ := ret
  have saved := stack.keep (a := a) (fun k lo _ => same k (by omega))
  obtain ⟨u, live, zero, run⟩ := refusedReservation hit saved (held.preserved keep) bit
  exact ⟨_, _, _, live, zero, run, fun k away => same k (by omega)⟩

private theorem Writes.paid (room : 160 ≤ base)
    (same : Outside (base-160) (charge base (reserveRAM m base total) cost) a) :
    Writes base (storeLE a 8 (base+24) len) m := by
  intro k frame stored args ticks
  have old : a k = m k := by
    rw [same k (by omega)]
    unfold charge
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    exact reserveRAM.keep args
  exact (store_outside _ _ _ _ _ stored).trans old

theorem Writes.fields {bytes : Nat}
    (same : Writes base a m) (h : SetupFields m base p wire len bytes)
    (saved : readLE a 8 (base+24) = bytes) :
    SetupFields a base p wire len bytes := by
  have read (n i : Nat) (away : (i+n ≤ 24 ∨ 32 ≤ i) ∧
      (i+n ≤ 56 ∨ 80 ≤ i) ∧ (i+n ≤ 100 ∨ 104 ≤ i)) :
      readLE a n (base + i) = readLE m n (base + i) :=
    read_same _ _ fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)
  exact ⟨(read 8 48 (by decide)).trans h.workspaceSlot,
    (read 8 80 (by decide)).trans h.workspace, (read 4 96 (by decide)).trans h.spent, saved,
    (read 4 104 (by decide)).trans h.dispatches, (read 4 108 (by decide)).trans h.hashCalls,
    (read 4 112 (by decide)).trans h.hashBlocks, (read 8 128 (by decide)).trans h.length,
    (read 8 136 (by decide)).trans h.pos, (read 1 144 (by decide)).trans h.ordinal,
    (read 1 145 (by decide)).trans h.inactive, (read 8 152 (by decide)).trans h.program,
    (read 8 160 (by decide)).trans h.programLength, (read 8 432 (by decide)).trans h.wire⟩

theorem Returned.paid {bytes : Nat}
    (ret : Returned domain s w (reserveRAM m base total) (base-160) base (some cost))
    (stack : Stack domain base (standaloneArgs r) pc (reserveRAM m base total))
    (held : Fixed base (standaloneArgs r) w)
    (fields : SetupFields m base p wire len bytes) (size : readLE m 8 (base+440) = bytes)
    (room : 160 ≤ base) (small : cost ≤ 4000000) :
    Prepared domain s r m base pc p wire len bytes cost := by
  obtain ⟨_, t, a, keep, bit, hit, same⟩ := ret
  change Outside _ (charge base (reserveRAM m base total) cost) a at same
  have upper (k : Nat) (lo : base+432 ≤ k) : a k = reserveRAM m base total k := by
    rw [same k (by omega)]
    unfold charge
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  have saved := stack.keep (a := a) (fun k lo _ => upper k (by omega))
  have bytesRead : readLE a 8 (base+440) = bytes :=
    (read_same _ _ fun k lo hi => (upper k (by omega)).trans (reserveRAM.keep (by omega))).trans size
  have balance : readLE a 4 (base+100) = (4*cost).toUInt32.toNat := by
    rw [UInt32.toNat_ofNat_of_lt' (show 4*cost < 2^32 by omega)]
    exact (read_same _ _ fun k lo hi => same k (by omega)).trans (read_store _ _ _ _ (by omega))
  obtain ⟨u, run, fixed, loaded⟩ :=
    paidReservation hit saved (held.preserved keep) bit bytesRead balance
  have writes : Writes base (storeLE a 8 (base+24) bytes) m := Writes.paid room same
  have fits : bytes < 256^8 := size ▸ read_fits m 8 _
  exact ⟨_, _, _, run, saved.keep (fun k lo hi => store_outside _ _ _ _ _ (by omega)),
    fixed, loaded, writes.fields fields (read_store _ _ _ _ fits), writes⟩

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
