import CellWriteResidentRun

/-! Reach the actual function pointer in the workspace's external table.
  Expose the full callback ABI without assuming any backend behavior. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

variable {table target : Nat}

structure External (domain : Nat → Prop) (v : Registers) (m : RAM)
    (workspace table target : Nat) : Prop where
  pointer : Field domain v m 8 workspace table
  store : Field domain v m 8 (table+8) (address target)

structure StoreCall (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (cell machine workspace width index p n : Nat) : Prop
    extends InWorkspace domain v w pc m workspace index n where
  link : w 1 = address (cell+58)
  machinePtr : w 10 = machine
  destination : w 11 = residentPtr workspace width index
  source : w 12 = p
  size : w 13 = n

theorem AtResident.store (h : AtResident domain v w pc m machine workspace width index p n)
    (code : ResidentCode (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (cell+54) w m)
    (data : External domain v m workspace table target) (bound : n ≤ 520) :
    ∃ t, StoreCall domain v t pc m cell machine workspace width index p n ∧
      Link.AtPC text domain s (fuel+4) target t m := by
  have := data.pointer.room
  have := data.store.room
  have fits : readLE m 8 (table+8) < 2^64 := read_fits _ _ _
  rw [data.store.value] at fits
  have keep (op : Alu) : Fixed w (externalRegs op w table (address target) cell) :=
    ((((Fixed.refl w).put 13 _ (by decide)).put 14 _ (by decide)).put 13 _ (by decide)).put
      1 _ (by decide)
  refine ⟨_, ⟨⟨h.toFrame.move (keep rv), h.len, h.reg, h.ws⟩, rfl, h.target, h.destination,
    h.data, (show rv.plus (w 8) 0 = n by rw [h.len]; exact Nat.mod_eq_of_lt (by omega))⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.external, h.ws, show rv.plus workspace 0 = workspace from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load data.pointer.mapped data.pointer.value ?_
  rw [show rv.plus table 8 = table+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load data.store.mapped data.store.value ?_
  rw [target_aligned fits (by unfold address origin; omega), dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

theorem ResidentCode.wide (code : ResidentCode (loadLinked text 0) cell)
    (layout : Layout (loadLinked text 0) cell) (select : Select (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel cell v m)
    (args : Request domain v pc m machine d index p n mask)
    (data : Resident domain v m machine workspace width)
    (backend : External domain v m workspace table target)
    (ordinary : 2 ^ index &&& mask = 0) (wide : width < n) :
    ∃ t, StoreCall domain v t pc (saved v m) cell machine workspace width index p n ∧
      Link.AtPC text domain s (fuel+17+14+4) target t (saved v m) := by
  obtain ⟨_, active, _, step⟩ := select.run layout image hit args
  rw [destination, if_pos ordinary] at step
  obtain ⟨w, ready, test⟩ :=
    code.choose image step active (data.savedFields args.toStack) args.small
  rw [if_neg (Nat.not_le.mpr wide)] at test
  exact ready.store code image test
    ⟨{backend.pointer with value := backend.pointer.savedWord args.toStack},
      {backend.store with value := backend.store.savedWord args.toStack}⟩ args.bound

/-- A zero callback result skips the length update. The callback's
    memory effects are retained on both exits. -/
theorem StoreCall.resume
    (call : StoreCall domain v w pc m cell machine workspace width index p n)
    (code : ResidentCode (loadLinked text 0) cell) (layout : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (ready : Ready s t (ptr (cell+58))) (mem : Covers s a domain)
    (same : Restores w t) (keep : ∀ k, base v+8 ≤ k → k < v 2 → a k = m k)
    (storage : Region domain v workspace (4080+15*width)) (small : index < 15) (bound : n ≤ 520) :
    if t 10 = 0 then ∃ fuel u, Preserved v u ∧ u 10 = 0 ∧ Link.AtPC text domain s fuel pc u a
    else Wrote text domain v pc (setLength a (workspace+2016) index n) s := by
  have active := call.restored same keep
  have test : Link.AtPC text domain s 1 (if t 10 = 0 then cell+59 else cell+66) t a := by
    apply image.segment (by decide) ready mem
    rw [code.result]
    by_cases zero : t 10 = 0
    · rw [if_neg (fun ne => ne zero), if_pos zero]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos zero, if_neg zero]
    exact Link.Reaches.tail _ _ _ _
  split
  · rename_i zero
    rw [if_pos zero] at test
    obtain ⟨_, held, status, done⟩ := active.toFrame.finish layout image
      (test.then_tail image (by decide) (code.reject rv t))
    exact ⟨_, _, held, status.trans zero, done⟩
  rename_i nonzero
  rw [if_neg nonzero] at test
  exact active.complete code layout image test storage small bound

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
