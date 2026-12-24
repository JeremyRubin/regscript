import InputSetupMachine

/-! Declared pooled leaves load a 32-bit balance with lw. The following
  sw preserves all bits even when the loaded register has sign extension. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel p stream len wire q : Nat} {ticks : UInt32}

theorem SetupCode.loadTicks (code : SetupCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+179) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (declared : w 9 = w 10) (pool : readLE m 8 (base+24) = q) (nonnull : q ≠ 0)
    (mapped : Mapped domain 4 q) (balance : readLE m 4 q = ticks.toNat) :
    ∃ t, Link.AtPC text domain s (fuel+7) (start+253) t (storeLE m 4 (base+84) ticks.toNat) ∧
      Fixed base caller t ∧ t 21 = w 21 ∧ t 10 = rv.signed 32 ticks.toNat := by
  have branch := code.declared rv w
  rw [if_neg (show ¬ (w 9 ≠ w 10) from fun ne => ne declared)] at branch
  have first := hit.then_tail image (by decide) branch
  have := stack.top
  have := stack.room
  have src : rv.plus (w 2) 24 = base+24 := by
    rw [fixed.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have slot : Mapped domain 8 (base+24) := fun k lo hi => stack.mapped k (by omega) (by omega)
  have next : Link.AtPC text domain s (fuel+3) (start+182) (put w 10 q) m := by
    apply first.then_segment image (k := 2) (by decide)
    rw [code.pooled, src]
    refine Link.Reaches.load slot pool ?_
    rw [if_neg nonnull]
    exact Link.Reaches.tail _ _ _ _
  have low : rv.low (rv.signed 32 ticks.toNat) = ticks.toNat := by
    have := ticks.toNat_lt
    change sx 32 ticks.toNat % 2^32 = _
    unfold sx
    split <;> omega
  have qword : q < 2^64 := pool ▸ read_fits m 8 _
  have live := ((fixed.write 10 q (by decide)).write 10 q (by decide)).write 10
    (rv.signed 32 ticks.toNat) (by decide)
  refine ⟨_, ?_, live, rfl, rfl⟩
  apply next.then_segment image (k := 4) (by decide)
  rw [code.ticks, show put w 10 q 2 = w 2 from rfl, src, fixed.sp,
    show rv.plus base 84 = base+84 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load slot pool ?_
  rw [show rv.plus q 0 = q from Nat.mod_eq_of_lt qword]
  exact Link.Reaches.load mapped balance (Link.Reaches.store low (Link.Reaches.tail _ _ _ _))

theorem SetupCode.run (code : SetupCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s w (ptr (start+157))) (ram : Covers s m domain)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (auth : w 10 ≠ 0) (declared : w 9 = 0xdb) (arg : w 18 = wire)
    (program : readLE m 8 (base+424) = wire)
    (workspace : readLE m 8 (base+32) = p)
    (descriptor : Mapped domain 16 (w 19)) (room : w 19+16 ≤ 2^64)
    (apart : w 19+16 ≤ base+80 ∨ base+424 ≤ w 19)
    (data : readLE m 8 (w 19) = stream) (length : readLE m 8 (w 19+8) = len)
    (pool : readLE m 8 (base+24) = q) (nonnull : q ≠ 0)
    (mapped : Mapped domain 4 q) (safe : q+4 ≤ base+64 ∨ base+424 ≤ q)
    (balance : readLE m 4 q = ticks.toNat) :
    Link.ThroughFills text domain (fun back => ∃ t a,
      Link.AtPC text domain back 23 (start+253) t a ∧ Fixed base caller t ∧
      t 21 = w 21 ∧ t 10 = rv.signed 32 ticks.toNat ∧ SetupWrites base a m ∧
      SetupFields a base p wire len (w 21) ticks ∧
      a = setupRAM m base p (w 20) stream len wire (w 21) ticks) s := by
  obtain ⟨n, eq, _⟩ := ready.gprs 20
  have size : w 21 < 2^64 := by change n.toNat = w 21 at eq; rw [← eq]; exact n.isLt
  apply code.fill image ready ram stack fixed auth
  intro back u ready ram same
  have initialized := code.initialize image ready ram same stack fixed arg workspace descriptor
    room apart data length
  have kept : SetupWrites base (machineRAM m base p (w 20) stream len wire (w 21)) m :=
    machineRAM.keep
  have nextStack := stack.keep (fun k lo _ => kept k (by omega))
  have leaf : machineRegs rv u stream len p 9 = machineRegs rv u stream len p 10 :=
    (same 9 (by decide) rfl).trans declared
  have slot := (kept.read 8 24 (by decide)).trans pool
  have tick := (read_same _ _ (fun k lo hi => kept k (by omega))).trans balance
  obtain ⟨t, reached, live, bytes, loaded⟩ := code.loadTicks image initialized nextStack
    (fixed.machine same stream len p) leaf slot nonnull mapped tick
  have fits : len < 2^64 := length ▸ read_fits m 8 _
  exact .done ⟨t, _, reached, live, bytes.trans (same 21 (by decide) rfl), loaded,
    setupRAM.keep, setupRAM.fields workspace program fits size, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
