import ZstdTableReader

/-! Predefined sequence tables delegate to build_fse. Check the
  default distribution address, size and log, the log store, the
  call and the continuation after the builder restores the ABI. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def sp (w : Registers) := w 2-16
def saved (w : Registers) (m : RAM) := storeLE m 8 (sp w+8) (w 1)
def building (w : Registers) (m : RAM) :=
  storeLE (saved w m) 4 (logAddress w) (defaultLog (w 13))

structure BuilderCall (w t : Registers) : Prop where
  kept : ∀ i, volatile i = false → i ≠ 1 → i ≠ 2 → t i = w i
  stack : t 2 = sp w
  link : t 1 = address (ZstdPC.table+26)
  table : t 10 = w 12
  log : t 11 = defaultLog (w 13)
  data : t 12 = defaultData (w 13)
  count : t 13 = defaultSize (w 13)

structure Predefined (domain : Nat → Prop) (w : Registers) (m : RAM) : Prop where
  index : w 13 < 3
  mode : w 14 = 0
  room : 16 ≤ w 2
  stack : Mapped domain 16 (sp w)
  rom : Link.Rodata domain dataAddress rodata m
  safe : 0x1bdc8 ≤ sp w ∨ w 2 ≤ 0x1bd80
  log : logAddress w+4 ≤ 2^64
  away : logAddress w+4 ≤ sp w ∨ w 2 ≤ logAddress w

variable {domain : Nat → Prop} {s : Cpu} {w t u : Registers}
  {m a : RAM} {fuel pc : Nat}

private def paramsAt (w : Registers) := defaults rv (put (enter rv w) 2 (sp w))

private theorem locations (op : Alu) (w : Registers) :
    defaults op w 10 = op.plus (op.plus 0x1c000 (2^64-0x268)) (w 16) ∧
    defaults op w 13 = op.plus (op.plus 0x1c000 (2^64-0x250)) (op.left (w 13) 3) ∧
    defaults op w 16 = op.plus (op.plus 0x1c000 (2^64-0x25c)) (w 16) := ⟨rfl,rfl,rfl⟩

private theorem paramsAt.addresses (idx : w 13 < 3) :
    rv.plus (paramsAt w 10) 0 = 0x1bd98+w 13*4 ∧
    rv.plus (paramsAt w 13) 0 = 0x1bdb0+w 13*8 ∧
    rv.plus (paramsAt w 16) 0 = 0x1bda4+w 13*4 := by
  let r := put (enter rv w) 2 (sp w)
  obtain ⟨logs, pointers, sizes⟩ := locations rv r
  change rv.plus (defaults rv r 10) 0 = _ ∧ rv.plus (defaults rv r 13) 0 = _ ∧
    rv.plus (defaults rv r 16) 0 = _
  have off : r 16 = w 13*4 := enter.offset idx
  have stride : rv.left (r 13) 3 = w 13*8 := by
    rw [show r 13 = w 13 from rfl]
    change slli _ 3 = _
    rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [logs, pointers, sizes, stride, off]
  simp only [rv, add]
  omega

private theorem loadParams (hit : Link.AtPC text domain s fuel ZstdPC.table w m)
    (h : Predefined domain w m) :
    Link.AtPC text domain s (fuel+18) (ZstdPC.table+18) (paramsAt w) (saved w m) := by
  have := h.room
  have mode := h.mode
  have start := zstd_sequence_table.lower verifier_image hit (by omega)
  rw [if_neg (by omega)] at start
  obtain ⟨_, _, ready, _⟩ := hit
  obtain ⟨word, val, _⟩ := ready.gprs ⟨1, by decide⟩
  change word.toNat = w 2 at val
  have fits : w 2 < 2^64 := val ▸ word.isLt
  have move : rv.plus (w 2) (2^64-16) = sp w := by
    simp only [rv, add, sp]; omega
  have pushed : Link.AtPC text domain s (fuel+8) (ZstdPC.table+8)
      (put (enter rv w) 2 (sp w)) (saved w m) := by
    apply start.then_segment verifier_image (k := 2) (by decide)
    rw [← Verifier.code, zstd_sequence_table.save, (enter.keep _) 2 rfl, (enter.keep _) 1 rfl]
    dsimp only
    rw [move, show rv.plus (sp w) 8 = sp w+8 from Nat.mod_eq_of_lt (by unfold sp; omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  exact pushed.then_tail verifier_image (by decide) (zstd_sequence_table.constants _ _)

private theorem savedWord {p n x : Nat} (h : Predefined domain w m)
    (word : WordAt domain m n p x) (lo : 0x1bd80 ≤ p) (hi : p+n ≤ 0x1bdc8) :
    WordAt domain (saved w m) n p x := by
  have top := Nat.sub_add_cancel h.room
  have := h.safe
  refine ⟨word.1, (read_same _ _ ?_).trans word.2⟩
  intro i low high
  apply store_outside
  unfold sp at *
  omega

private theorem logRegister (op : Alu) (w : Registers) :
    defaults op (put (enter rv w) 2 (sp w)) 15 = enter rv w 15 := rfl

private theorem invoke (hit : Link.AtPC text domain s fuel ZstdPC.table w m)
    (h : Predefined domain w m) :
    Link.AtPC text domain s (fuel+26) ZstdPC.buildFse
      (put (builder rv (paramsAt w) (defaultLog (w 13)) (defaultData (w 13))
        (defaultSize (w 13))) 1 (address (ZstdPC.table+26))) (building w m) := by
  have idx := h.index
  have rom := Constants.release h.rom idx
  have logs := savedWord h rom.log (by omega) (by omega)
  have data := savedWord h rom.ptr (by omega) (by omega)
  have size := savedWord h rom.size (by omega) (by omega)
  obtain ⟨a, b, c⟩ := paramsAt.addresses idx
  have := h.log
  have ptr : rv.plus (paramsAt w 15) 0 = logAddress w := by
    rw [show paramsAt w 15 = enter rv w 15 from logRegister rv w, enter.log idx (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have bound := (params (w 13)).2.2.1
  have low : rv.low (rv.signed 32 (defaultLog (w 13))) = defaultLog (w 13) := by
    rw [signedSmall bound]
    exact Nat.mod_eq_of_lt (by omega)
  have ready := loadParams hit h
  have call : Link.AtPC text domain s (fuel+24) (ZstdPC.table+24)
      (builder rv (paramsAt w) (defaultLog (w 13)) (defaultData (w 13))
        (defaultSize (w 13))) (building w m) := by
    apply ready.then_segment verifier_image (k := 6) (by decide)
    rw [← Verifier.code, zstd_sequence_table.prepare, a, b, c, ptr]
    exact Link.Reaches.load logs.1 logs.2 (Link.Reaches.load data.1 data.2
      (Link.Reaches.load size.1 size.2 (Link.Reaches.store low (Link.Reaches.tail _ _ _ _))))
  exact call.then_tail verifier_image (by decide) (Replay.direct_call zstd_sequence_table.call _)

private theorem builderValues (op : Alu) (t : Registers) (x y z p : Nat) :
    let r := put (builder op t x y z) 1 p
    r 10 = op.plus (t 12) 0 ∧ r 11 = op.signed 32 x ∧
    r 12 = op.plus y 0 ∧ r 13 = op.signed 32 z := ⟨rfl,rfl,rfl,rfl⟩

theorem zstdBuildFse (hit : Link.AtPC text domain s fuel ZstdPC.table w m)
    (h : Predefined domain w m) :
    ∃ t, BuilderCall w t ∧ Link.AtPC text domain s (fuel+26) ZstdPC.buildFse t (building w m) := by
  have call := invoke hit h
  obtain ⟨_, _, ready, _⟩ := hit
  obtain ⟨word, val, _⟩ := ready.gprs ⟨11, by decide⟩
  change word.toNat = w 12 at val
  obtain ⟨_, _, log, size, ptr⟩ := params (w 13)
  obtain ⟨a, b, c, d⟩ := builderValues rv (paramsAt w) (defaultLog (w 13))
    (defaultData (w 13)) (defaultSize (w 13)) (address (ZstdPC.table+26))
  refine ⟨_, ⟨?_, rfl, rfl, a.trans ?_, b.trans (signedSmall log),
    c.trans (Nat.mod_eq_of_lt ptr), d.trans (signedSmall size)⟩, call⟩
  · intro i q link stack
    have away : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 16 := by
      simp [volatile] at q; omega
    simp only [builder, paramsAt, defaults, put, link, stack, away, ↓reduceIte]
    exact enter.keep w i q
  rw [show paramsAt w 12 = w 12 from rfl]
  exact Nat.mod_eq_of_lt (val ▸ word.isLt)

theorem zstdAfterBuildFse (h : Predefined domain w m) (link : w 1 = address pc)
    (call : BuilderCall w t) (same : Preserved t u)
    (keep : ∀ i, sp w+8 ≤ i → i < w 2 → a i = building w m i)
    (stack : w 2 < 2^64) (fits : address pc < 2^64)
    (hit : Link.AtPC text domain s fuel (ZstdPC.table+26) u a) :
    ∃ r, Preserved w r ∧ r 10 = 1 ∧ Link.AtPC text domain s (fuel+5) pc r a := by
  have top : sp w+16 = w 2 := Nat.sub_add_cancel h.room
  have restored : readLE a 8 (sp w+8) = w 1 := by
    refine Eq.trans (read_same _ _ ?_) (read_store m _ _ _ (by rw [link]; exact fits))
    intro i lo hi
    have := h.away
    rw [keep i lo (by omega), building, store_outside _ _ _ _ _ (by omega)]
    rfl
  let r := put (put (put u 10 1) 1 (w 1)) 2 (w 2)
  have popped : Link.AtPC text domain s (fuel+3) (ZstdPC.table+29) r a := by
    apply hit.then_segment verifier_image (k := 3) (by decide)
    rw [← Verifier.code, zstd_sequence_table.restore, same 2 rfl, call.stack,
      show rv.plus (sp w) 8 = sp w+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (sp w) 16 = w 2 from (Nat.mod_eq_of_lt (by omega)).trans top]
    exact Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega))
      restored (Link.Reaches.tail _ _ _ _)
  have intact : Preserved w r := by
    intro i q
    by_cases stack : i = 2
    · subst i; rfl
    by_cases ra : i = 1
    · subst i; rfl
    have ne : i ≠ 10 := by simp [volatile] at q; omega
    simp only [r, put, stack, ra, ne, ↓reduceIte]
    exact (same i q).trans (call.kept i q ra stack)
  have step := zstd_sequence_table.returnBit rv r
  rw [alignedLink popped ((intact 1 rfl).trans link), dispatch_zero,
    show r 10 = 1 from rfl, show rv.mask 1 1 = 1 from rfl] at step
  exact ⟨_, intact.trans (Preserved.put_reg _ _ _ rfl), rfl,
    popped.then_tail verifier_image (by decide) step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
