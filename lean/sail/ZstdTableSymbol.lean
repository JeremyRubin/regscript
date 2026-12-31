import ZstdTableTake
import ZstdTableConstants

/-! The single-symbol table consumes one input byte, then compares it
  with the alphabet size in the release image. An invalid symbol leaves
  Input advanced. A valid symbol also writes the four-byte entry and
  zeroes the corresponding log. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def installed (w : Registers) (m : RAM) (x : Nat) :=
  let entry := storeLE (storeLE (storeLE m 2 (w 12) 0) 1 (w 12+2) x) 1 (w 12+3) 0
  storeLE entry 4 (logAddress w) 0

structure SymbolInput (domain : Nat → Prop) (w : Registers) (m : RAM) (src n : Nat) : Prop
    extends Cursor domain w m src n where
  positive : n ≠ 0
  data : src ≠ 0
  bound : src+1 < 2^64
  source : Mapped domain 1 src
  away : src < w 11 ∨ w 11+16 ≤ src
  rom : WordAt domain m 4 (0x1bda0+w 13*4) (alphabet (w 13))
  separate : 0x1bda0+w 13*4+4 ≤ w 11 ∨ w 11+16 ≤ 0x1bda0+w 13*4

structure Target (w : Registers) : Prop where
  table : w 12+4 ≤ 2^64
  log : logAddress w+4 ≤ 2^64

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m a : RAM} {start build fuel pc src n : Nat}

theorem alphabet.small (i : Nat) : alphabet i ≤ 53 := by
  unfold alphabet
  split <;> try split
  all_goals omega

private theorem symbolAddress (op : Alu) (t : Registers) (x : Nat) :
    alphabetPtr op t x 11 = op.plus (op.plus 0x1c000 (2^64-0x260)) (t 16) := rfl

structure SymbolRegs (w : Registers) (x : Nat) (t : Registers) : Prop where
  same : Preserved w t
  value : t 10 = x
  table : t 12 = w 12
  offset : t 15 = enter rv w 15

private theorem stepSymbol {r : Registers} {x y i : Nat}
    (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+54) r a)
    (idx : i < 3) (offset : r 16 = i*4) (data : r 10 = src) (bound : src < 2^64)
    (source : Mapped domain 1 src) (value : readLE a 1 src = x)
    (rom : WordAt domain a 4 (0x1bda0 + i*4) y) (small : y ≤ 53) :
    Link.AtPC text domain s (fuel+6) (if x ≥ y then start+70 else start+60)
      (put (alphabetPtr rv r x) 11 y) a := by
  have addr : alphabetPtr rv r x 11 = 0x1bda0 + i*4 := by
    rw [symbolAddress, offset, show rv.plus 0x1c000 (2^64-0x260) = 0x1bda0 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have signed : rv.signed 32 y = y := by
    change sx 32 y = _
    rw [sx, if_pos (by omega)]
  apply hit.then_segment image (k := 6) (by decide)
  rw [code.symbol, data, show rv.plus src 0 = src from Nat.mod_eq_of_lt bound]
  refine Link.Reaches.load source value ?_
  dsimp only
  rw [addr, show rv.plus (0x1bda0 + i*4) 0 = 0x1bda0 + i*4 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load rom.1 rom.2 ?_
  rw [signed]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem symbolValues (op : Alu) (w : Registers) (src n : Nat) :
    advance op (put w 13 n) src 16 = w 16 ∧ advance op (put w 13 n) src 10 = src := ⟨rfl,rfl⟩

private theorem savedRegs (op : Alu) (w : Registers) (src n x y : Nat) :
    SymbolRegs w x (put (alphabetPtr op (symbolRegs w src n) x) 11 y) := by
  let p := alphabetPtr op (symbolRegs w src n) x
  have saved : Preserved w p := by
    intro i q
    have away : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at q; omega
    simp only [p, alphabetPtr, put, away, ↓reduceIte]
    exact symbolRegs.keep w src n i q
  exact ⟨saved.trans (Preserved.put_reg _ _ _ rfl), rfl, rfl, rfl⟩

theorem Code.readSymbol (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (h : SymbolInput domain w m src n) :
    let x := readLE m 1 src
    ∃ t, SymbolRegs w x t ∧ Link.AtPC text domain s (fuel+20)
      (if x ≥ alphabet (w 13) then start+70 else start+60) t (taken w m src n) := by
  have loaded := code.takeSymbol image hit h.toCursor h.positive h.data h.bound
  let x := readLE m 1 src
  let y := alphabet (w 13)
  let r := symbolRegs w src n
  let p := alphabetPtr rv r x
  have index := h.index
  have := h.bound
  have value : readLE (taken w m src n) 1 src = x :=
    read_same _ _ (fun i lo hi => taken.keep (by have := h.away; omega))
  have rom : readLE (taken w m src n) 4 (0x1bda0+w 13*4) = y :=
    (read_same _ _ (fun i lo hi => taken.keep (by have := h.separate; omega))).trans h.rom.2
  obtain ⟨off, ptr⟩ := symbolValues rv (enter rv w) src n
  refine ⟨put p 11 y, savedRegs rv _ _ _ _ _, ?_⟩
  exact stepSymbol (src := src) (x := x) (y := y) code image loaded index
    (off.trans (enter.offset index)) ptr (by omega)
    h.source value ⟨h.rom.1, rom⟩ (alphabet.small _)

theorem Code.installSymbol {x : Nat} (code : Code (loadLinked text 0) start build)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+60) t a)
    (link : w 1 = address pc) (regs : SymbolRegs w x t)
    (index : w 13 < 3) (small : x < 256) (target : Target w) :
    ∃ r, Preserved w r ∧ r 10 = 1 ∧
      Link.AtPC text domain s (fuel+7) pc r (installed w a x) := by
  have := target.table
  have := target.log
  refine ⟨put (put t 10 1) 10 1, ?_, rfl, ?_⟩
  · exact (regs.same.trans (Preserved.put_reg _ _ _ rfl)).trans (Preserved.put_reg _ _ _ rfl)
  apply hit.then_segment image (k := 7) (by decide)
  rw [code.install, regs.table, regs.value, regs.offset, enter.log index (by omega),
    show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 12) 2 = w 12+2 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 12) 3 = w 12+3 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (logAddress w) 0 = logAddress w from Nat.mod_eq_of_lt (by omega),
    show rv.byte x = x from Nat.mod_eq_of_lt small,
    alignedLink hit ((regs.same 1 rfl).trans link)]
  dsimp only
  rw [dispatch_zero]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.store rfl
    (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))))

theorem Code.singleTable (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (link : w 1 = address pc)
    (h : SymbolInput domain w m src n) (target : Target w) :
    let x := readLE m 1 src
    let a := taken w m src n
    ∃ r, Preserved w r ∧ r 10 = (decide (x < alphabet (w 13))).toNat ∧
      Link.AtPC text domain s (fuel+27) pc r (if x < alphabet (w 13) then installed w a x else a) := by
  obtain ⟨t, regs, step⟩ := code.readSymbol image hit h
  dsimp only
  by_cases valid : readLE m 1 src < alphabet (w 13)
  · rw [if_neg (by omega)] at step
    rw [if_pos valid, decide_eq_true valid]
    exact code.installSymbol image step link regs h.index (read_fits _ 1 _) target
  rw [if_pos (by omega)] at step
  rw [if_neg valid, decide_eq_false valid]
  obtain ⟨r, same, result, returned⟩ := code.reject image step link regs.same
  have full := returned.weaken 5
  rw [show 5+(fuel+20+2) = fuel+27 by omega] at full
  exact ⟨r, same, result, full⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
