import ZstdFseInitState
import ZstdFseInitVerifier

/-! Reach the first frequency check from the accepted log, or directly
  from the read_fse entry. The continuation quantifies over all ABI
  returns of memset, including arbitrary volatile registers. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {w r : Registers} {m : RAM} {s : Cpu} {fuel pc : Nat}

private theorem initialPower (bound : log w m ≤ 9) :
    rv.leftWord 32 (rv.mask (byte w m) 15) = 2^log w m := by
  have pow : 2^log w m ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) bound
  have shift : 32 <<< (byte w m%16) = 2^log w m := by
    rw [Nat.shiftLeft_eq, log, Nat.pow_add, Nat.mul_comm]
  rw [show rv.mask (byte w m) 15 = byte w m%16 from Nat.and_two_pow_sub_one_eq_mod _ 4]
  change sllw _ _ = _
  rw [sllw, slli, Nat.mod_eq_of_lt (show byte w m%16 < 32 by omega), shift,
    Nat.mod_eq_of_lt (show 2^log w m < 2^64 by omega), Nat.mod_eq_of_lt (by omega),
    sx, if_pos (by omega)]

private theorem initFixed (same : Restores (initCall w m) r) : Fixed w (maskRegs rv r) := by
  refine ⟨same 2 (by decide) rfl, ?_⟩
  intro i quiet ne free
  have away : i ≠ 1 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧
      i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 ∧
      i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 ∧ i ≠ 22 ∧ i ≠ 23 ∧ i ≠ 24 ∧
      i ≠ 28 ∧ i ≠ 29 ∧ i ≠ 30 ∧ i ≠ 31 := by
    simp [slots] at free
    simp [volatile] at quiet
    omega
  simp only [maskRegs, put, away, ↓reduceIte]
  rw [same _ away.1 quiet]
  simp only [initCall, setupRegs, logRegs, initial, put, ne, away, ↓reduceIte]

private theorem maskValues (op : Alu) (r : Registers) :
    let t := maskRegs op r
    t 16 = op.plus 0 2 ∧ t 7 = op.plus 0x55555000 0x555 ∧ t 28 = op.plus 0x33333000 0x333 ∧
    t 29 = op.plus 0x0f0f1000 (2^64-0xf1) ∧ t 31 = op.plus 0x01010000 0x101 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem masksReady (r : Registers) : WidthMasks (maskRegs rv r) := by
  obtain ⟨two,pairs,quads,bytes,scale⟩ := maskValues rv r
  refine ⟨two.trans ?_, pairs.trans ?_, quads.trans ?_, bytes.trans ?_, scale.trans ?_⟩
  all_goals change (_ + _) % 2^64 = _; omega

private theorem setupLeft (op : Alu) (z : Registers) :
    setupRegs op z 9 = op.plus (z 9) (2^64-1) := rfl

theorem initReady (h : Input domain w) (nonempty : size w m ≠ 0)
    (room : src w m+1 < 2^64) (bound : log w m ≤ 9) (same : Restores (initCall w m) r) :
    InitReady w m (maskRegs rv r) := by
  have next : r 21 = src w m+1 := (same 21 (by decide) rfl).trans (Nat.mod_eq_of_lt room)
  have remaining : r 19 = 2^log w m := (same 19 (by decide) rfl).trans (initialPower bound)
  have moved (n i : Nat) (quiet : volatile i = false) (ne : i ≠ 1)
      (arg : initCall w m i = rv.plus (w n) 0) : rv.plus (r i) 0 = w n := by
    rw [same i ne quiet, arg, show rv.plus (w n) 0 = w n from Nat.mod_eq_of_lt (h.fits n)]
    exact Nat.mod_eq_of_lt (h.fits n)
  refine ⟨masksReady r, initFixed same, next, show r 21 < 2^64 by omega, ?_, ?_, rfl, remaining,
    rfl, rfl, moved 14 24 rfl (by decide) rfl, (same 8 (by decide) rfl).trans (logValue w m),
    (same 20 (by decide) rfl).trans (initCall.dest h), moved 10 22 rfl (by decide) rfl,
    moved 11 23 rfl (by decide) rfl, ?_, rfl, rfl, ?_⟩
  · change r 9 = _
    rw [same 9 (by decide) rfl, initCall, put, if_neg (by decide), setupLeft,
      show logRegs rv (initial w m) (byte w m) 9 = size w m from rfl]
    have fit : size w m < 2^64 := read_fits m 8 (w 10+8)
    change (size w m+(2^64-1)) % 2^64 = _
    omega
  · change r 18 = _
    rw [same 18 (by decide) rfl]
    exact Nat.shiftRight_eq_div_pow (byte w m) 4
  · change (0+(2^64-1)) % 2^64 = 2^64-1
    omega
  change r 19 ≤ _
  rw [remaining]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) bound

theorem zstdFseInit (h : Input domain w) (nonempty : size w m ≠ 0)
    (room : src w m+1 < 2^64) (bound : log w m ≤ 9)
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+35)
      (logRegs rv (initial w m) (byte w m)) (saved w m)) :
    Link.ThroughFills text domain (fun back => ∃ t, InitReady w m t ∧
      Link.AtPC text domain back 18 (ZstdPC.readFse+68) t (initRAM w m)) s := by
  let u := logRegs rv (initial w m) (byte w m)
  have setup : Link.AtPC text domain s (fuel+13) (ZstdPC.readFse+48) (setupRegs rv u)
      (storeLE (saved w m) 4 (w 12) (log w m)) := by
    apply hit.then_segment verifier_image (by decide)
    rw [← Verifier.code, zstd_fse_init.setup, logValue,
      show rv.low (log w m) = log w m from Nat.mod_eq_of_lt (by omega),
      show logRegs rv (initial w m) (byte w m) 12 = w 12 from rfl,
      show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (h.fits 12)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have jump : Link.AtPC text domain s (fuel+15) 49153 (initCall w m)
      (storeLE (saved w m) 4 (w 12) (log w m)) :=
    setup.then_tail verifier_image (by decide) (Replay.direct_call zstd_fse_init.clear _)
  have dest := initCall.dest (m := m) h
  have zero : initCall w m 11 = 0 := rfl
  have len : initCall w m 12 = 106 := rfl
  have valid : Link.FillCall domain (initCall w m) (ZstdPC.readFse+50) := by
    have := h.top
    have := h.fits 2
    refine ⟨rfl, ?_, ?_⟩
    · rw [dest, len]; omega
    rw [dest, len]
    exact fun i lo hi => h.stack i (by omega) (by omega)
  apply Link.ThroughFills.call jump valid
  intro back r ready mem same
  rw [dest, zero, len] at mem
  refine .done ⟨_, initReady h nonempty room bound same, ?_⟩
  apply verifier_image.segment (v := maskRegs rv r) (after := initRAM w m) (by decide) ready mem
  rw [← Verifier.code, zstd_fse_init.masks]
  exact Link.Reaches.tail _ _ _ _

theorem zstdReadInit (h : Input domain w) (hit : Link.AtPC text domain s fuel ZstdPC.readFse w m)
    (link : w 1 = address pc) (limit : w 13 ≤ 9)
    (input : size w m ≠ 0 → src w m ≠ 0 → Mapped domain 1 (src w m) ∧
      (src w m < sp w ∨ w 2 ≤ src w m) ∧ src w m+1 < 2^64) :
    if size w m = 0 ∨ src w m = 0 ∨ w 13 < log w m then Rejected domain s fuel pc w m
    else Link.ThroughFills text domain (fun back => ∃ t, InitReady w m t ∧
      Link.AtPC text domain back 18 (ZstdPC.readFse+68) t (initRAM w m)) s := by
  have header := zstdReadHeader h hit link fun size src =>
    ⟨(input size src).1, (input size src).2.1⟩
  split
  · rw [if_pos (by assumption)] at header
    exact header
  rw [if_neg (by assumption)] at header
  exact zstdFseInit h (by omega) (input (by omega) (by omega)).2.2 (by omega) header

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
