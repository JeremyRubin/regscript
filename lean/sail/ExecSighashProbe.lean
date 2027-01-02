import ExecSighashSite

/-! The flag index is in s3. SLLW produces a one-byte mask in s2.
  A hit and a successful miss both pass the selected slot to the writer. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open WalkBatch.Preflight.Replay CSource.Sighash

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel writer : Nat} {flag : UInt8} {i : Fin 7}
  {c : Cache} {site : UInt32}

def bit (i : Fin 7) : UInt8 := 1 <<< i.val.toUInt8

theorem bit.ofByte (x : UInt8) (ok : x.toNat < 7) :
    bit ⟨x.toNat, ok⟩ = (1 <<< x) := by simp [bit]

structure Live (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (i : Fin 7) : Prop extends Frame domain v w pc m where
  machine : w 8 = v 10
  dest : w 9 = v 13
  index : w 19 = i.val
  mask : w 18 = (bit i).toNat

private theorem testBit (w : Registers) (idx : w 19 = i.val) :
    tested rv w 18 = (bit i).toNat := by
  change rv.leftWord (rv.plus 0 1) (w 19) = _
  rw [idx]
  exact (show ∀ j : Fin 7, rv.leftWord (rv.plus 0 1) j.val = (bit j).toNat by decide +kernel) i

private theorem empty (idx : w 19 = i.val) (mask : w 10 = c.mask.toNat) :
    tested rv w 10 = 0 ↔ ¬(c.mask &&& bit i != 0) = true := by
  change rv.mask (w 10) (tested rv w 18) = 0 ↔ _
  rw [mask, testBit w idx]
  change c.mask.toNat &&& (bit i).toNat = 0 ↔ _
  simp [← UInt8.toNat_inj]

theorem CacheCode.probe (code : CacheCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+482) w m)
    (live : Located domain v w pc m site flag) (ok : (VM.CCrypto.sighashSlot flag).toNat < 7)
    (old : SighashCache domain v m c) (above : v 2 ≤ v 10)
    (mapped : Mapped domain 352 (v 10)) (room : v 10+352 ≤ 2^64) :
    let i : Fin 7 := ⟨(VM.CCrypto.sighashSlot flag).toNat, ok⟩
    let a := SighashCache.selectRAM v m c site
    let next := c.atSite site
    ∃ u n, Live domain v u pc a i ∧ rv.mask (u 11) 255 = flag.toNat ∧
      u 12 = rv.signed 32 next.site.toNat ∧
      Link.AtPC text domain s n
        (if next.mask &&& (1 <<< VM.CCrypto.sighashSlot flag) != 0 then start+493 else start+498)
        u a := by
  intro i a next
  obtain ⟨r, k, held, mask, reached⟩ := code.select image hit live old above mapped room
  have idx : r 19 = i.val := held.index
  have eq : bit i = 1 <<< VM.CCrypto.sighashSlot flag := bit.ofByte _ ok
  have test := code.lookup rv r
  dsimp only at test
  have miss := empty idx mask
  rw [eq] at miss
  refine ⟨tested rv r, k+4, ⟨?_, held.machine, held.dest, idx, testBit r idx⟩, held.flagByte,
    ?_, ?_⟩
  · unfold tested
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact held.toFrame
  · unfold next
    rw [atSite_site]
    exact held.position
  unfold next
  split <;> rename_i present
  · rw [if_neg (fun h => miss.mp h present)] at test
    exact reached.then_tail image (by decide) test
  rw [if_pos (miss.mpr present)] at test
  exact reached.then_tail image (by decide) test

theorem slotAddress (machine : w 8 = v 10) (idx : w 19 = i.val)
    (room : v 10+352 ≤ 2^64) :
    rv.plus (rv.plus (w 8) (rv.left (w 19) 5)) 93 = SighashCache.slot v i := by
  have shift : rv.left i.val 5 = 32 * i.val :=
    (show ∀ j : Fin 7, rv.left j.val 5 = 32 * j.val by decide +kernel) i
  rw [machine,idx,shift]
  unfold SighashCache.slot
  rw [show rv.plus (v 10) (32 * i.val) = v 10 + 32 * i.val from Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem CacheCode.write (code : CacheCode (loadLinked text 0) start)
    (store : DigitsWrite (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+493) w m)
    (live : Live domain v w pc m i) (room : v 10+352 ≤ 2^64)
    {d : Digest} (out : SourceOp.Borrow domain m (SighashCache.slot v i) d.val) :
    ∃ u, Write text domain s v u pc writer (start+737) m (SighashCache.slot v i) d.val := by
  let t := payload rv w
  have before := hit.then_tail image (by decide) (code.writer rv w)
  have args := before.then_tail image (by decide) (store.args rv t)
  have call := args.then_tail image (by decide) (RV64.Replay.direct_call store.call _)
  have frame : Frame domain v t pc m := by
    unfold t payload
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  have saved := ((frame.put 10 (rv.plus (t 8) 0) (by decide)).put 11
    (rv.plus (t 9) 0) (by decide)).put 1 (address (start+737)) (by decide)
  refine ⟨_, saved, PolicyOp.Size.AtWord.fits call live.stack.fits ?_, rfl,
    (congrArg (rv.plus · 0) live.machine).trans (Nat.mod_eq_of_lt (live.stack.fits 10)),
    (congrArg (rv.plus · 0) live.dest).trans (Nat.mod_eq_of_lt (live.stack.fits 13)),
    slotAddress live.machine live.index room, d.property.symm, out, ⟨_, call⟩, store.back⟩
  intro j other
  exact saved.fixed j (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
