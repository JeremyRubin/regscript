import RegScript.LookbackMeter

namespace RegScript.CSource.Lookback

def frameRequests : List MeterEvent → List MeterEvent
  | [] => []
  | .vm _ :: rest => frameRequests rest
  | .frame index :: rest => .frame index :: frameRequests rest

def vmWork : List MeterEvent → Nat
  | [] => 0
  | .vm amount :: rest => amount + vmWork rest
  | .frame _ :: rest => vmWork rest

theorem frameRequests_append (front back : List MeterEvent) :
    frameRequests (front ++ back) = frameRequests front ++ frameRequests back := by
  induction front with
  | nil => rfl
  | cons ev rest ih => cases ev <;> simp [frameRequests, ih]

theorem vmWork_append (front back : List MeterEvent) :
    vmWork (front ++ back) = vmWork front + vmWork back := by
  induction front with
  | nil => simp [vmWork]
  | cons ev rest ih => cases ev <;> simp [vmWork, ih, Nat.add_assoc]

/-- Non-frame charges cannot change cache state. On a specified execution
trace the bill depends on the ordered frame requests and the total VM
work. Rejection for a missing frame also survives this projection. -/
theorem bill_separate_vm (tariff : Nat → Option FrameTariff) (events : List MeterEvent)
    (resident : Option Nat) :
    bill tariff events resident =
      (bill tariff (frameRequests events) resident).map fun (final, cost) =>
        (final, cost + vmWork events) := by
  induction events generalizing resident with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | vm amount =>
      simp only [bill, eventCost, frameRequests, vmWork, Bind.bind, Option.bind]
      rw [ih]
      cases bill tariff (frameRequests rest) resident with
      | none => rfl
      | some result =>
        obtain ⟨slot, total⟩ := result
        simp [Option.map, Nat.add_left_comm]
    | frame index =>
      simp only [bill, frameRequests, vmWork]
      cases eventCost tariff resident (.frame index) with
      | none => simp [Option.bind]
      | some result =>
        obtain ⟨next, cost⟩ := result
        simp only [Bind.bind, Option.bind]
        rw [ih]
        cases bill tariff (frameRequests rest) next with
        | none => rfl
        | some result =>
          obtain ⟨slot, total⟩ := result
          simp [Option.map, Nat.add_assoc]

/-- For the final receipt, changing where VM charges are interleaved
with the same frame requests preserves acceptance, the last resident
frame and the remaining balance. This concerns declared traces, not
the timing of side effects or the point at which a failing handler stops. -/
theorem meter_vm_placement (tariff : Nat → Option FrameTariff)
    (a b : List MeterEvent) (resident : Option Nat) (work : Nat)
    (sameFrames : frameRequests a = frameRequests b) (sameWork : vmWork a = vmWork b) :
    meter tariff a resident work = meter tariff b resident work := by
  rw [meter_eq_bill, meter_eq_bill, bill_separate_vm tariff a, bill_separate_vm tariff b,
    sameFrames, sameWork]

theorem meter_vm_bound (tariff : Nat → Option FrameTariff)
    (events : List MeterEvent) (resident final : Option Nat) (work remaining : Nat)
    (paid : meter tariff events resident work = some (final, remaining)) :
    remaining + vmWork events ≤ work := by
  rw [meter_eq_bill, bill_separate_vm tariff events] at paid
  cases frameBill : bill tariff (frameRequests events) resident with
  | none => simp [frameBill] at paid
  | some charge =>
    obtain ⟨slot, fee⟩ := charge
    simp only [frameBill, Option.map_some, Bind.bind, Option.bind_some] at paid
    split at paid
    · cases paid
      omega
    · contradiction

/-- Adjacent VM charges may be grouped into a single charge without
changing the meter result. Kept separate from the frame order. -/
theorem meter_normalize_vm (tariff : Nat → Option FrameTariff)
    (events : List MeterEvent) (resident : Option Nat) (work : Nat) :
    meter tariff events resident work =
      meter tariff (.vm (vmWork events) :: frameRequests events) resident work := by
  have kept : frameRequests (frameRequests events) = frameRequests events := by
    induction events with
    | nil => rfl
    | cons ev rest ih => cases ev <;> simp [frameRequests, ih]
  have free : vmWork (frameRequests events) = 0 := by
    clear kept
    induction events with
    | nil => rfl
    | cons ev rest ih => cases ev <;> simp [frameRequests, vmWork, ih]
  exact meter_vm_placement tariff _ _ resident work (by simp [frameRequests, kept])
    (by simp [vmWork, free])

end RegScript.CSource.Lookback
