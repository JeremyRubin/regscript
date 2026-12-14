import RegScript.CSourceLookbackRead
import RegScript.LZ4Fuel

namespace RegScript.CSource.Lookback

/-- The work attributable to one valid frame. Raw frames occupy the
resident slot too, even though they borrow bytes directly from the wire. -/
inductive FrameTariff where
  | raw
  | compressed (payloadLength decodedLength sequences : Nat)
  deriving DecidableEq, Repr

def FrameTariff.work : FrameTariff → Nat
  | .raw => 0
  | .compressed payload decoded sequences => refillByteWork payload decoded + sequences

inductive MeterEvent where
  | frame (index : Nat)
  | vm (amount : Nat)
  deriving DecidableEq, Repr

/-- A request evicts the old resident on any miss, including a raw-frame
miss. A VM charge leaves the resident alone. -/
def eventCost (tariff : Nat → Option FrameTariff) (resident : Option Nat) :
    MeterEvent → Option (Option Nat × Nat)
  | .vm amount => some (resident, amount)
  | .frame index =>
    if resident = some index then some (resident, 0)
    else (tariff index).map fun f => (some index, f.work)

/-- The total bill for a fixed, ordered sequence of reads and VM charges.
An unavailable frame has no bill. -/
def bill (tariff : Nat → Option FrameTariff) :
    List MeterEvent → Option Nat → Option (Option Nat × Nat)
  | [], resident => some (resident, 0)
  | event :: rest, resident => do
    let (next, amount) ← eventCost tariff resident event
    let (final, total) ← bill tariff rest next
    pure (final, amount + total)

/-- Metered C load and debit order, projected to its resident index and
remaining work. Each individual event can reject for insufficient work. -/
def meter (tariff : Nat → Option FrameTariff) :
    List MeterEvent → Option Nat → Nat → Option (Option Nat × Nat)
  | [], resident, work => some (resident, work)
  | event :: rest, resident, work => do
    let (next, amount) ← eventCost tariff resident event
    if amount ≤ work then meter tariff rest next (work - amount) else none

theorem meter_eq_bill (tariff : Nat → Option FrameTariff) (events : List MeterEvent)
    (resident : Option Nat) (work : Nat) :
    meter tariff events resident work = (do
      let (final, amount) ← bill tariff events resident
      if amount ≤ work then some (final, work - amount) else none) := by
  induction events generalizing resident work with
  | nil => simp [meter, bill]
  | cons event rest ih =>
    cases cost : eventCost tariff resident event with
    | none => simp [meter, bill, cost, Option.bind]
    | some debit =>
      obtain ⟨next, amount⟩ := debit
      simp only [meter, bill, cost, Bind.bind, Option.bind]
      by_cases enough : amount ≤ work
      · rw [if_pos enough, ih]
        cases tail : bill tariff rest next with
        | none => rfl
        | some account =>
          obtain ⟨final, total⟩ := account
          have funded : total ≤ work - amount ↔ amount + total ≤ work := by omega
          simp only [Bind.bind, Option.bind, pure, funded]
          split <;> simp_all <;> omega
      · rw [if_neg enough]
        cases tail : bill tariff rest next with
        | none => rfl
        | some account =>
          obtain ⟨final, total⟩ := account
          simp [show ¬amount + total ≤ work by omega]

/-- A later part of a walk starts with the exact resident and balance left
by the earlier part, including a scan followed by execution. -/
theorem meter_append (tariff : Nat → Option FrameTariff) (before after : List MeterEvent)
    (resident : Option Nat) (work : Nat) :
    meter tariff (before ++ after) resident work = (do
      let (next, remaining) ← meter tariff before resident work
      meter tariff after next remaining) := by
  induction before generalizing resident work with
  | nil => rfl
  | cons event rest ih =>
    cases cost : eventCost tariff resident event with
    | none => simp [meter, cost, Option.bind]
    | some account =>
      obtain ⟨next, amount⟩ := account
      simp only [List.cons_append, meter, cost, Bind.bind, Option.bind]
      split
      · exact ih next (work - amount)
      · rfl

/-- Reading another frame and then rewinding incurs a second miss charge,
even when the intervening frame was raw. -/
theorem rewind_bill (tariff : Nat → Option FrameTariff) {a b : Nat} (distinct : a ≠ b)
    {first second : FrameTariff} (atA : tariff a = some first) (atB : tariff b = some second) :
    bill tariff [.frame a, .frame b, .frame a] none =
      some (some a, first.work + second.work + first.work) := by
  simp [bill, eventCost, atA, atB, distinct, Ne.symm distinct, Option.bind, Nat.add_assoc]

def expandedBytes (tariff : Nat → Option FrameTariff) (resident : Option Nat) : MeterEvent → Nat
  | .frame index =>
    if resident = some index then 0
    else match tariff index with
      | some (.compressed _ size _) => size
      | _ => 0
  | .vm _ => 0

private theorem expansion_le_charge (tariff : Nat → Option FrameTariff)
    (resident next : Option Nat) (event : MeterEvent) (cost : Nat)
    (paid : eventCost tariff resident event = some (next, cost)) :
    expandedBytes tariff resident event ≤ 8 * cost := by
  cases event with
  | vm => simp [expandedBytes]
  | frame index =>
    by_cases hit : resident = some index
    · simp [expandedBytes, hit]
    · cases lookup : tariff index with
      | none => simp [eventCost, hit, lookup] at paid
      | some frame =>
        cases frame with
        | raw => simp [expandedBytes, hit, lookup]
        | compressed payload size sequences =>
          simp [eventCost, hit, lookup, FrameTariff.work] at paid
          simp [expandedBytes, hit, lookup, ← paid.2, refillByteWork]
          omega

def totalExpansion (tariff : Nat → Option FrameTariff) : List MeterEvent → Option Nat → Nat
  | [], _ => 0
  | event :: rest, resident =>
    match eventCost tariff resident event with
    | none => 0
    | some (next, _) => expandedBytes tariff resident event + totalExpansion tariff rest next

/-- An affordable trace can expand at most eight output bytes per work
unit. Cache hits, raw frames and VM charges add no expansion bytes. -/
theorem expansion_bound (tariff : Nat → Option FrameTariff) (events : List MeterEvent)
    (resident final : Option Nat) (work remaining : Nat)
    (funded : meter tariff events resident work = some (final, remaining)) :
    totalExpansion tariff events resident ≤ 8 * (work - remaining) := by
  induction events generalizing resident work with
  | nil => simp [totalExpansion]
  | cons event rest ih =>
    cases paid : eventCost tariff resident event with
    | none => simp [meter, paid, Option.bind] at funded
    | some charge =>
      obtain ⟨next, cost⟩ := charge
      simp only [meter, paid, Bind.bind, Option.bind] at funded
      by_cases enough : cost ≤ work
      · simp only [if_pos enough] at funded
        have first := expansion_le_charge tariff resident next event cost paid
        have later := ih next (work - cost) funded
        have left : remaining ≤ work - cost := by
          rw [meter_eq_bill] at funded
          cases tail : bill tariff rest next with
          | none => simp [tail, Option.bind] at funded
          | some account =>
            obtain ⟨slot, amount⟩ := account
            simp only [tail, Bind.bind, Option.bind] at funded
            split at funded
            · cases funded
              exact Nat.sub_le _ _
            · contradiction
        simp only [totalExpansion, paid]
        omega
      · simp [enough] at funded

open LZ4Block.Incremental in
/-- After the byte debit, a previously validated compressed frame has a
fixed tariff. Even a different source memory and remaining budget cannot
change the charge for a successful refill of its immutable wire bytes. -/
theorem certified_refill (wire : Bytes) (capacity work remaining : Nat)
    (fs : List FrameRecord) (admittedWire : wire.length ≤ 4000000)
    (indexed : index wire capacity work = some (fs, remaining))
    (f : FrameRecord) (member : f ∈ fs) (shift : Nat)
    (lo : 14 ≤ shift) (hi : shift ≤ 16) (size : UInt32)
    (positive : 0 < size.toNat) (bounded : size.toNat ≤ 2^shift)
    (initialFuel : Nat) (certificate : State)
    (valid : Pulls size.toNat (start f.payload size.toNat initialFuel) (some certificate))
    (w : Charge.Work) (budget : w.spent.toNat + w.remaining.toNat < 2^32)
    (byteFunded : refillByteWork f.payload.length size.toNat ≤ w.remaining.toNat)
    (memory : LZ4.Ring.Memory) :
    let tariff := FrameTariff.compressed f.payload.length size.toNat (initialFuel - certificate.fuel)
    ∃ byteMeter result,
      Charge.debit (refillByteWork f.payload.length size.toNat) w = some (true, byteMeter) ∧
      LZ4.Calls (2^shift) size.toNat (start f.payload size.toNat byteMeter.remaining.toNat) memory result ∧
      (result.isSome = true ↔ tariff.work ≤ w.remaining.toNat) ∧
      ∀ t final, result = some (t, final) →
        t.history = certificate.history ∧
        Charge.debit (initialFuel - certificate.fuel) byteMeter =
          some (true, ⟨w.spent + tariff.work.toUInt32, w.remaining - tariff.work.toUInt32⟩) := by
  obtain ⟨_, _, bounds⟩ := index_admitted wire capacity work fs remaining admittedWire indexed
  obtain ⟨_, _, _, _, payload⟩ := bounds f member
  obtain ⟨bytes, out, paid, left, calls, _, checked⟩ :=
    funded_refill wire capacity work remaining fs admittedWire indexed f member shift lo hi
      size positive bounded w budget byteFunded memory
  rw [payload] at calls
  let fee := refillByteWork f.payload.length size.toNat
  let sequences := initialFuel - certificate.fuel
  let tariff := FrameTariff.compressed f.payload.length size.toNat sequences
  have allowance : sequences ≤ bytes.remaining.toNat ↔ tariff.work ≤ w.remaining.toNat := by
    change sequences ≤ bytes.remaining.toNat ↔ fee + sequences ≤ w.remaining.toNat
    rw [left]
    omega
  have available := valid.succeeds_iff_funded bytes.remaining.toNat
  refine ⟨bytes, out, paid, calls, ?_, ?_⟩
  · rw [← allowance, ← available]
    cases out with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨t, ran⟩
      have none : Pulls size.toNat (start f.payload size.toNat bytes.remaining.toNat) none :=
        calls.projects
      cases none.deterministic ran
    | some pair =>
      simp only [Option.isSome_some, true_iff]
      exact ⟨pair.1, calls.projects⟩
  · intro t final returned
    have projected := calls.projects
    rw [returned] at projected
    have ran : Pulls size.toNat (start f.payload size.toNat bytes.remaining.toNat) (some t) :=
      projected
    obtain ⟨history, exactCount⟩ := valid.stable ran
    obtain ⟨_, _, _, next, paidSeq, spent, remainingWork⟩ := checked t final returned
    rw [← exactCount] at paidSeq spent
    have enough := allowance.mp (available.mp ⟨t, ran⟩)
    have totalFits : tariff.work < 2^32 := by omega
    have debitNat : tariff.work.toUInt32.toNat = tariff.work := UInt32.toNat_ofNat_of_lt' totalFits
    have writes : next =
        (⟨w.spent + tariff.work.toUInt32, w.remaining - tariff.work.toUInt32⟩ : Charge.Work) := by
      have le : tariff.work.toUInt32 ≤ w.remaining := by
        simpa [UInt32.le_iff_toNat_le, debitNat] using enough
      cases next with
      | mk nextSpent nextRemaining =>
        simp only [Charge.Work.mk.injEq, ← UInt32.toNat_inj]
        have spentExact : (w.spent + tariff.work.toUInt32).toNat = w.spent.toNat + tariff.work := by
          rw [UInt32.toNat_add, debitNat, Nat.mod_eq_of_lt (by omega)]
        rw [spentExact, UInt32.toNat_sub_of_le _ _ le, debitNat]
        change nextSpent.toNat = w.spent.toNat + (fee + sequences) ∧
          nextRemaining.toNat = w.remaining.toNat - (fee + sequences)
        change nextSpent.toNat = w.spent.toNat + fee + sequences at spent
        change nextRemaining.toNat = t.fuel at remainingWork
        change sequences = bytes.remaining.toNat - t.fuel at exactCount
        have fundedCount := ran.refuel.1
        change t.fuel ≤ bytes.remaining.toNat at fundedCount
        omega
    exact ⟨history.symm, writes ▸ paidSeq⟩

open LZ4Block.Incremental in
/-- The sequence certificate can be built at the original witness
budget. Rejection at that allowance makes the compressed frame
unavailable to every funded refill during the walk. -/
theorem invalid_refill (wire : Bytes) (capacity work remaining : Nat)
    (fs : List FrameRecord) (admittedWire : wire.length ≤ 4000000)
    (indexed : index wire capacity work = some (fs, remaining))
    (f : FrameRecord) (member : f ∈ fs) (shift : Nat)
    (lo : 14 ≤ shift) (hi : shift ≤ 16) (size : UInt32)
    (positive : 0 < size.toNat) (bounded : size.toNat ≤ 2^shift)
    (rejected : Pulls size.toNat (start f.payload size.toNat work) none)
    (w : Charge.Work) (budget : w.spent.toNat + w.remaining.toNat < 2^32)
    (remainingBound : w.remaining.toNat ≤ work)
    (byteFunded : refillByteWork f.payload.length size.toNat ≤ w.remaining.toNat)
    (memory : LZ4.Ring.Memory) :
    ∃ byteMeter, Charge.debit (refillByteWork f.payload.length size.toNat) w = some (true, byteMeter) ∧
      LZ4.Calls (2^shift) size.toNat (start f.payload size.toNat byteMeter.remaining.toNat) memory none := by
  obtain ⟨_, _, bounds⟩ := index_admitted wire capacity work fs remaining admittedWire indexed
  obtain ⟨_, _, _, _, payload⟩ := bounds f member
  obtain ⟨bytes, out, paid, left, calls, _, _⟩ :=
    funded_refill wire capacity work remaining fs admittedWire indexed f member shift lo hi
      size positive bounded w budget byteFunded memory
  rw [payload] at calls
  have result := rejected.rejects_with_less_fuel (show bytes.remaining.toNat ≤ work by omega) calls.projects
  refine ⟨bytes, paid, ?_⟩
  cases out <;> simp_all

end RegScript.CSource.Lookback
