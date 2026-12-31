import ZstdFseHeader
import ZstdTableDelegates
import ZstdTableRun

/-! The first sequence table uses max_log[LL] = 9. A missing byte or
  a first low nibble above four rejects the block. The FSE stack is
  below the block save area and the byte is read from the caller's
  original input span. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {domain : Nat → Prop} {s : Cpu} {w t u : Registers} {m : RAM} {fuel pc : Nat}

theorem FirstTable.readerInput (input : Input domain w) (call : FirstTable w m t ZstdPC.block)
    (args : Table.ReaderCall t u) (hit : Link.AtPC text domain s fuel ZstdPC.readFse u (tableRAM w m))
    (room : 208 ≤ sp w) (stack : Mapped domain 208 (sp w-208)) :
    Fse.Input domain u := by
  have pos := args.input.trans call.data
  have base : u 2 = sp w := (args.kept 2 rfl).trans call.stack
  have := input.top
  have := input.fits 2
  have frame : Fse.sp u = sp w-208 := by unfold Fse.sp; rw [base]
  have covers : Mapped domain 208 (Fse.sp u) := frame.symm ▸ stack
  have cur : Mapped domain 16 (u 10) := by
    rw [pos]
    exact fun i lo hi => input.mapped i (by omega) (by omega)
  refine ⟨?_, by omega, covers, cur, by omega, by omega⟩
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, val, _⟩ := ready.gprs ⟨i-1, by omega⟩
    change word.toNat = u (i-1+1) at val
    rw [Nat.sub_add_cancel physical.1] at val
    rw [← val]; exact word.isLt
  have q : volatile i = false := by simp [volatile]; omega
  rw [args.kept i q, call.kept i q (by omega) (by simp [slots]; omega)]
  exact input.fits i

theorem FirstTable.readerCursor (input : Input domain w) (call : FirstTable w m t ZstdPC.block)
    (args : Table.ReaderCall t u) (present : modeIndex w m < w 12) :
    Fse.src u (tableRAM w m) = symbolPtr w m ∧
    Fse.size u (tableRAM w m) = symbolLeft w m := by
  rw [Fse.src, Fse.size, args.input, call.data]
  exact tableRAM.input input present

theorem llByte (input : Input domain w) (ptr : Fse.src u (tableRAM w m) = symbolPtr w m)
    (source : w 2 ≤ w 11 ∨ w 11+w 12 ≤ sp w-208) (pos : symbolLeft w m ≠ 0) :
    Fse.byte u (tableRAM w m) = llSymbol w m := by
  rw [Fse.byte, ptr, llSymbol]
  unfold symbolLeft at pos
  refine read_same _ _ (fun i lo hi => (tableRAM.scratch w m).outside input.space i ?_)
  unfold symbolPtr at lo hi
  omega

private theorem classify {a : RAM} {p n x : Nat} (h : Fse.Input domain u)
    (hit : Link.AtPC text domain s fuel ZstdPC.readFse u a) (link : u 1 = address pc)
    (ptr : Fse.src u a = p) (size : Fse.size u a = n) (nz : p ≠ 0)
    (limit : u 13 = 9)
    (mapped : n ≠ 0 → Mapped domain 1 p ∧ (p < Fse.sp u ∨ u 2 ≤ p))
    (peek : n ≠ 0 → Fse.byte u a = x) :
    if n = 0 ∨ x%16 > 4 then Fse.Rejected domain s fuel pc u a
    else Link.AtPC text domain s (fuel+20) (ZstdPC.readFse+35)
      (Fse.logRegs rv (Fse.initial u a) x) (Fse.saved u a) := by
  have run := Fse.zstdReadHeader h hit link
  rw [size, ptr] at run
  specialize run (fun pos _ => mapped pos)
  rw [limit] at run
  by_cases pos : n = 0
  · rw [if_pos (.inl pos)] at run
    rw [if_pos (.inl pos)]
    exact run
  rw [Fse.log, peek pos] at run
  split
  · rw [if_pos (by omega)] at run
    exact run
  rw [if_neg (by omega)] at run
  exact run

theorem FirstTable.readerRejected (call : FirstTable w m t ZstdPC.block)
    (input : Input domain w) (link : w 1 = address pc)
    (args : Table.ReaderCall t u) (h : Fse.Input domain u)
    (run : Fse.Rejected domain s (fuel+20) (ZstdPC.block+165) u (tableRAM w m)) :
    ∃ r, Preserved w r ∧ r 10 = 0 ∧ Link.AtPC text domain s (fuel+73) pc r
      (Fse.saved u (tableRAM w m)) := by
  have base : u 2 = sp w := (args.kept 2 rfl).trans call.stack
  obtain ⟨v, same, status, done⟩ := run
  have keep (i : Nat) (lo : sp w+744 ≤ i) (_hi : i < w 2) :
      Fse.saved u (tableRAM w m) i = tableRAM w m i :=
    Fse.saved.outside h i (.inr (by omega))
  have fail := zstdBlockAfterFirstTable input link call (args.kept.trans same) keep done
  rw [if_pos status] at fail
  exact fail

theorem zstdFirstFse (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w m))
    (input : Input domain w) (link : w 1 = address pc) (call : FirstTable w m t ZstdPC.block)
    (mode : modeByte w m/64 = 2) (bound : w 10+12 < 2^64)
    (rom : Link.Rodata domain dataAddress rodata m)
    (away : dataAddress+rodata.length ≤ sp w ∨ w 2 ≤ dataAddress)
    (present : modeIndex w m < w 12) (room : 208 ≤ sp w)
    (stack : Mapped domain 208 (sp w-208))
    (source : w 2 ≤ w 11 ∨ w 11+w 12 ≤ sp w-208) :
    ∃ u, Table.ReaderCall t u ∧
    let a := tableRAM w m
    if symbolLeft w m = 0 ∨ llSymbol w m%16 > 4 then
      ∃ r, Preserved w r ∧ r 10 = 0 ∧ Link.AtPC text domain s (fuel+73) pc r (Fse.saved u a)
    else Link.AtPC text domain s (fuel+40) (ZstdPC.readFse+35)
      (Fse.logRegs rv (Fse.initial u a) (llSymbol w m)) (Fse.saved u a) := by
  obtain ⟨r, args, ret, reader⟩ := zstdFirstReader hit input call mode bound rom away
  have h := call.readerInput input args reader room stack
  have base : r 2 = sp w := (args.kept 2 rfl).trans call.stack
  obtain ⟨ptr, size⟩ := call.readerCursor input args present
  have := input.top
  have nz : symbolPtr w m ≠ 0 := by unfold symbolPtr; omega
  have mapped (pos : symbolLeft w m ≠ 0) : Mapped domain 1 (symbolPtr w m) ∧
      (symbolPtr w m < Fse.sp r ∨ r 2 ≤ symbolPtr w m) := by
    unfold symbolLeft at pos
    unfold symbolPtr Fse.sp
    exact ⟨fun i lo hi => input.source i (by omega) (by omega), by omega⟩
  have peek := llByte input ptr source
  have limit : r 13 = 9 := by rw [args.max, call.ll]; rfl
  have run := classify h reader ret ptr size nz limit mapped peek
  refine ⟨r, args, ?_⟩
  dsimp only
  split at run
  · rw [if_pos (by assumption)]
    exact call.readerRejected input link args h run
  rw [if_neg (by assumption)]
  exact run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
