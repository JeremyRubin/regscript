import InputSetupMachine

/-! The pooled path loads the signed tick word twice from the saved
  pointer. The debit later recovers the unsigned value in a register. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel p stream len wire q : Nat} {ticks : UInt32}

theorem SetupCode.loadTicks (code : SetupCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+162) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (pool : readLE m 8 (base+40) = q) (nonnull : q ≠ 0)
    (mapped : Mapped domain 4 q) (balance : readLE m 4 q = ticks.toNat) :
    ∃ t, Link.AtPC text domain s (fuel+5) (start+184) t m ∧
      Fixed base caller t ∧ t 10 = rv.signed 32 ticks.toNat := by
  have := stack.top
  have := stack.room
  have src : rv.plus (w 2) 40 = base+40 := by
    rw [fixed.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have slot : Mapped domain 8 (base+40) := fun k lo hi => stack.mapped k (by omega) (by omega)
  have next : Link.AtPC text domain s (fuel+2) (start+164) (put w 10 q) m := by
    apply hit.then_segment image (k := 2) (by decide)
    rw [code.pooled, src]
    refine Link.Reaches.load slot pool ?_
    rw [if_neg nonnull]
    exact Link.Reaches.tail _ _ _ _
  have qword : q < 2^64 := pool ▸ read_fits m 8 _
  have live := ((fixed.write 10 q (by decide)).write 10 q (by decide)).write 10
    (rv.signed 32 ticks.toNat) (by decide)
  refine ⟨_, ?_, live, rfl⟩
  apply next.then_segment image (k := 3) (by decide)
  rw [code.ticks, show put w 10 q 2 = w 2 from rfl, src]
  refine Link.Reaches.load slot pool ?_
  rw [show rv.plus q 0 = q from Nat.mod_eq_of_lt qword]
  exact Link.Reaches.load mapped balance (Link.Reaches.tail _ _ _ _)

theorem SetupCode.run {slot env bytes : Nat} (code : SetupCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s w (ptr (start+140))) (ram : Covers s m domain)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (auth : w 10 ≠ 0) (arg : w 8 = wire)
    (item : readLE m 8 (base+32) = slot) (size : readLE m 8 (base+24) = bytes)
    (context : readLE m 8 (base+8) = env)
    (program : readLE m 8 (base+432) = wire)
    (workspace : readLE m 8 (base+48) = p)
    (descriptor : Mapped domain 16 slot) (room : slot+16 ≤ 2^64)
    (apart : slot+16 ≤ base+96 ∨ base+432 ≤ slot)
    (data : readLE m 8 slot = stream) (length : readLE m 8 (slot+8) = len)
    (pool : readLE m 8 (base+40) = q) (nonnull : q ≠ 0)
    (mapped : Mapped domain 4 q) (safe : q+4 ≤ base+80 ∨ base+432 ≤ q)
    (balance : readLE m 4 q = ticks.toNat) :
    Link.ThroughFills text domain (fun back => ∃ t a,
      Link.AtPC text domain back 21 (start+184) t a ∧ Fixed base caller t ∧
      t 10 = rv.signed 32 ticks.toNat ∧ SetupWrites base a m ∧
      SetupFields a base p wire len bytes ∧
      a = setupRAM m base p env stream len wire bytes) s := by
  apply code.fill image ready ram stack fixed auth
  intro back u ready ram same
  have initialized := code.initialize image ready ram same stack fixed arg item size workspace context
    descriptor
    room apart data length
  have kept : SetupWrites base (setupRAM m base p env stream len wire bytes) m :=
    setupRAM.keep
  have nextStack := stack.keep (fun k lo _ => kept k (by omega))
  have saved := (kept.read 8 40 (by decide)).trans pool
  have tick := (read_same _ _ (fun k lo hi => kept k (by omega))).trans balance
  obtain ⟨t, reached, live, loaded⟩ := code.loadTicks image initialized nextStack
    (fixed.machine same slot stream len bytes p env) saved nonnull mapped tick
  have fits : len < 2^64 := length ▸ read_fits m 8 _
  exact .done ⟨t, _, reached, live, loaded,
    setupRAM.keep, setupRAM.fields workspace program fits size, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
