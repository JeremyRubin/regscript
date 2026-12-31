import WalkExecAllShaHeader
import ExecStreamSourceCode
import WalkExecInitialModel

/-! Load the linked IV span into the stream frame and select the
  resident source route from the low seven bits of the mode. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {s : Cpu} {t u : Registers}
  {a m : RAM} {slots fuel ext pc : Nat}
  {args : Bytes}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {source segments ptr : Nat}

theorem StreamFrame.temp (h : StreamFrame domain t u pc m f) (i n : Nat)
    (ok : volatile i = true ∨ i = 1) : StreamFrame domain t (put u i n) pc m f := by
  have ne : i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 18 := by simp [volatile] at ok; omega
  have allowed : volatile i = true ∨ i ∈ ExtensionOp.slots.map Prod.fst := by
    rcases ok with ok | rfl
    · exact .inl ok
    exact .inr (by decide)
  exact ⟨h.toFrame.put i n allowed, (if_neg (Ne.symm ne.1)).trans h.machine,
    (if_neg (Ne.symm ne.2.1)).trans h.dst, (if_neg (Ne.symm ne.2.2)).trans h.rd, h.fields⟩

theorem StreamFrame.keep (h : StreamFrame domain t u pc m f) (kept : Preserved u v)
    (same : ∀ i, ExtensionOp.base t+1236 ≤ i → i < t 2 → a i = m i) :
    StreamFrame domain t v pc a f := by
  have := h.stack.top
  refine ⟨h.toFrame.keep kept (fun i lo hi => same i (by omega) hi),
    (kept 8 rfl).trans h.machine, (kept 9 rfl).trans h.dst, (kept 18 rfl).trans h.rd, ?_⟩
  have eq (i n : Nat) (lo : 1236 ≤ i) (hi : i ≤ 1239) (old : Field t m i n) : Field t a i n :=
    (read_same _ _ (fun j l r => same j (by omega) (by omega))).trans old
  exact ⟨eq _ _ (by decide) (by decide) h.fields.modeByte,
    eq _ _ (by decide) (by decide) h.fields.output, eq _ _ (by decide) (by decide) h.fields.entries,
    eq _ _ (by decide) (by decide) h.fields.framing⟩

theorem StreamFrame.addr (h : StreamFrame domain t u pc m f) {i : Nat} (low : i < 3904) :
    rv.plus (u 2) i = ExtensionOp.base t + i := by
  have := h.stack.top
  have := h.stack.fits 2
  rw [h.sp]; exact Nat.mod_eq_of_lt (by omega)

theorem streamStateMask (wire : Encoding args f) :
    rv.mask (flag f) 127 = f.state.toNat := by
  have eq (x : UInt8) : rv.mask x.toNat 127 = (x &&& 127).toNat := by
    exact (show ∀ i : Fin 256, rv.mask i.val 127 = (UInt8.ofFin i &&& 127).toNat
      by decide +kernel) x.toFin
  cases wire <;> rw [flag_pack] <;> exact eq _

def ivSpan (t : Registers) (m : RAM) :=
  storeLE (storeLE m 8 (ExtensionOp.base t+1216) 0x1b974) 8 (ExtensionOp.base t+1224) 40

theorem ivSpan.keep {i : Nat} (out : i < ExtensionOp.base t+1216 ∨ ExtensionOp.base t+1232 ≤ i) :
    ivSpan t m i = m i := by
  unfold ivSpan
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem StreamFrame.init (h : StreamFrame domain t u pc m f)
    (code : Stream.SourceCode (loadLinked text 0) ext source segments)
    (image : Link.Image text) (rom : Link.Rodata domain dataAddress rodata m)
    (wire : Encoding args f) (size : u 10 = f.count)
    (hit : Link.AtPC text domain s fuel (ext+213) u m) :
    ∃ v, StreamFrame domain t v pc (ivSpan t m) f ∧ v 10 = f.count ∧ v 11 = f.state.toNat ∧
      Link.AtPC text domain s (fuel+10) (if f.state = 32 then ext+235 else ext+223) v (ivSpan t m) := by
  let r := stateRegs rv u (flag f) 0x1b974 40
  have regs : StreamFrame domain t r pc m f := by
    unfold r stateRegs
    iterate 7 refine StreamFrame.temp ?_ _ _ (.inl rfl)
    exact h
  have mask := streamStateMask wire
  refine ⟨r, regs.keep (fun _ _ => rfl) (fun i lo hi => ivSpan.keep (by omega)), size, mask, ?_⟩
  have ptr := rom.load (offset := 0x5a0) (n := 8) (by decide +kernel)
  have len := rom.load (offset := 0x5a8) (n := 8) (by decide +kernel)
  apply hit.then_segment image (by decide)
  rw [code.state, h.addr (i := 1236) (by decide), h.addr (i := 1216) (by decide),
    h.addr (i := 1224) (by decide)]
  refine Link.Reaches.load (fun i lo hi => h.stack.mapped i (by omega) (by omega))
    h.fields.modeByte ?_
  refine Link.Reaches.load ptr.1 (ptr.2.trans (show _ = 0x1b974 by decide +kernel)) ?_
  refine Link.Reaches.load len.1 (len.2.trans (show _ = 40 by decide +kernel)) ?_
  refine Link.Reaches.store rfl (Link.Reaches.store rfl ?_)
  dsimp only
  rw [mask, show rv.plus 0 32 = 32 from rfl]
  by_cases state : f.state = 32
  · rw [if_pos state, if_pos (show f.state.toNat = 32 from congrArg UInt8.toNat state)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg state, if_neg (fun eq : f.state.toNat = 32 => state (UInt8.toNat_inj.mp eq))]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
