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
    extends Frame domain v w pc m where
  len : w 8 = n
  reg : w 18 = index
  ws : w 9 = workspace
  link : w 1 = address (cell+54)
  machinePtr : w 10 = machine
  destination : w 11 = residentPtr workspace width index
  source : w 12 = p
  size : w 13 = n

theorem AtResident.store (h : AtResident domain v w pc m machine workspace width index p n)
    (code : ResidentCode (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (cell+48) w m)
    (data : External domain v m workspace table target) (small : index < 15)
    (bound : n ≤ 520) (dstFits : residentPtr workspace width index < 2^64) :
    ∃ t, StoreCall domain v t pc m cell machine workspace width index p n ∧
      Link.AtPC text domain s (fuel+6) target t m := by
  have := data.pointer.room
  have := data.store.room
  have fits : readLE m 8 (table+8) < 2^64 := read_fits _ _ _
  rw [data.store.value] at fits
  have keep (op : Alu) : Fixed w (externalRegs op w table (address target) cell) :=
    ((((((Fixed.refl w).put 15 _ (by decide)).put 15 _ (by decide)).put 18 _ (by decide)).put
    11 _ (by decide)).put 8 _ (by decide)).put 1 _ (by decide)
  have len : rv.plus (w 13) 0 = n := by rw [h.len]; exact Nat.mod_eq_of_lt (by omega)
  have reg : rv.plus (w 11) 0 = index := by rw [h.reg]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, ⟨h.toFrame.move (keep rv), len, reg, h.ws, rfl, h.target, ?_, h.data, h.len⟩, ?_⟩
  · change rv.plus (w 14) 0 = residentPtr workspace width index
    rw [h.destination]; exact Nat.mod_eq_of_lt dstFits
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
      Link.AtPC text domain s (fuel+13+10+6) target t (saved v m) := by
  obtain ⟨_, active, _, step⟩ := select.run layout image hit args
  rw [destination, if_pos ordinary] at step
  obtain ⟨w, ready, test⟩ :=
    code.choose image step active (data.savedFields args.toStack) args.small
  rw [if_neg (Nat.not_le.mpr wide)] at test
  exact ready.store code image test
    ⟨{backend.pointer with value := backend.pointer.savedWord args.toStack},
      {backend.store with value := backend.store.savedWord args.toStack}⟩ args.small args.bound
    (by
      have := data.positive
      have := data.storage.room
      have := residentBound (width := width) args.small
      unfold residentPtr
      omega)

/-- A zero callback result skips the length update. The callback's
    memory effects are retained on both exits. -/
theorem StoreCall.resume
    (call : StoreCall domain v w pc m cell machine workspace width index p n)
    (code : ResidentCode (loadLinked text 0) cell) (layout : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (ready : Ready s t (ptr (cell+54))) (mem : Covers s a domain)
    (same : Restores w t) (keep : ∀ k, base v ≤ k → k < v 2 → a k = m k)
    (storage : Region domain v workspace (3080+15*width)) (small : index < 15) (bound : n ≤ 520) :
    if t 10 = 0 then ∃ fuel u, Preserved v u ∧ u 10 = 0 ∧ Link.AtPC text domain s fuel pc u a
    else Wrote text domain v pc (setLength a (workspace+1036) index n) s := by
  have frame := (call.toFrame.move (.ofRestores same)).keep keep
  have fixed : Fixed t (resumeArgs rv t 18 8) :=
    ((Fixed.refl t).put 11 _ (by decide)).put 13 _ (by decide)
  have active : InWorkspace domain v (resumeArgs rv t 18 8) pc a workspace index n := by
    refine ⟨frame.move fixed, ?_, ?_, (same 9 (by decide) rfl).trans call.ws⟩
    · change rv.plus (t 8) 0 = n
      rw [same 8 (by decide) rfl, call.len]; exact Nat.mod_eq_of_lt (by omega)
    · change rv.plus (t 18) 0 = index
      rw [same 18 (by decide) rfl, call.reg]; exact Nat.mod_eq_of_lt (by omega)
  have test : Link.AtPC text domain s 3 (if t 10 = 0 then cell+57 else cell+69)
      (resumeArgs rv t 18 8) a := by
    apply image.segment (by decide) ready mem
    rw [code.result]; dsimp only
    by_cases zero : t 10 = 0
    · rw [if_neg (fun ne => ne zero), if_pos zero]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos zero, if_neg zero]
    exact Link.Reaches.tail _ _ _ _
  split
  · rename_i zero
    rw [if_pos zero] at test
    obtain ⟨_, held, status, done⟩ := (active.toFrame.move
      ((Fixed.refl _).put 14 _ (by decide))).finish layout image
      (test.then_tail image (by decide) (code.reject rv (resumeArgs rv t 18 8)))
    exact ⟨_, _, held, status, done⟩
  rename_i nonzero
  rw [if_neg nonzero] at test
  exact active.complete code layout image test storage small bound

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
