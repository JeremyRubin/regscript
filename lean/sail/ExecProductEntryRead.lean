import ExecProductEntryCode

/-! Read the extra destination only for the accumulating form.
  The other form leaves the reader untouched and retains the
  kind's low nibble at the same stack address. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM} {text : List Nat}
  {pc product byte fuel p len : Nat} {kind high : UInt8} {bs : Bytes}

private theorem EntryCode.initialize (code : EntryCode (loadLinked text 0) product byte)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel product v m)
    (stack : Stack domain v pc) (op : v 12 = kind.toNat) :
    ∃ w a, Active domain v w pc a ∧ (∀ i, i < base v ∨ v 2 ≤ i → a i = m i) ∧
      readLE a 1 (base v+15) = kind.toNat%16 ∧
      Link.AtPC text domain s (fuel+8+8) (if kind = 12 then product+16 else product+30) w a := by
  obtain ⟨first, frame⟩ := code.toLayout.enter image hit stack
  let r := put v 2 (base v)
  let t := initial rv r
  let z := storeLE (saved v m) 1 (base v+15) (kind.toNat%16)
  have := stack.top
  have := stack.fits 2
  have clean (i : Nat) : rv.plus (v i) 0 = v i := Nat.mod_eq_of_lt (stack.fits i)
  have held : Frame domain v t pc (saved v m) := by
    unfold t initial
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact frame
  refine ⟨t, z, ⟨held.keep (.refl _) (fun k lo _ => store_outside _ _ _ _ _ (by omega)),
    clean 10, clean 13, clean 12, clean 11⟩,
    fun i away => (store_outside _ _ _ _ _ (by omega)).trans (saved.keep stack.room (by omega)),
    read_store _ _ _ _ (by omega), ?_⟩
  apply first.then_segment image (by decide)
  rw [code.init]
  have low : rv.byte (t 10) = kind.toNat%16 := by
    change (v 12 &&& (2^4-1))%256 = _
    rw [op, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have sp : rv.plus (r 2) 15 = base v+15 := by
    change rv.plus (base v) 15 = _
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [sp]
  refine Link.Reaches.store low ?_
  have eq : r 12 = t 11 ↔ kind = 12 := by
    change v 12 = 12 ↔ _
    rw [op]
    exact ⟨fun h => UInt8.toNat_inj.mp h, fun h => by rw [h]; rfl⟩
  by_cases acc : kind = 12
  · rw [if_neg (fun ne => ne (eq.mpr acc)), if_pos acc]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (mt eq.mp acc), if_neg acc]
  exact Link.Reaches.tail _ _ _ _

private theorem EntryCode.read (code : EntryCode (loadLinked text 0) product byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (product+16) w a)
    (active : Active domain v w pc a) (same : ∀ i, i < base v ∨ v 2 ≤ i → a i = m i)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len a (high::bs)) (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    ∃ z, Scratch v z m ∧
      if 16 ≤ high.toNat then PolicyOp.Answer text domain s v pc z false
      else ∃ n t, Active domain v t pc z ∧ OperandReader (v 11) p len z bs ∧
        readLE z 1 (base v+15) = high.toNat ∧ Link.AtPC text domain s n (product+26) t z := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.call] at setup
  let r := put (highArgs rv w) 1 (address (product+20))
  have start : Link.AtPC text domain s (fuel+4) byte r a :=
    hit.then_tail leaf.toImage (by decide) setup
  have := active.stack.top
  have := active.stack.fits 2
  have rd : r 10 = v 11 := by
    change rv.plus (w 18) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dst : r 11 = base v+15 := by
    change rv.plus (w 2) 15 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, keep, ok, done, tail, stored⟩ := operand_byte leaf start (pc := product+20)
    rfl rd dst header wire input (by omega) (by omega) (by omega)
  let z := storeLE (OperandReader.advance (v 11) len (high::bs) 1 a) 1 (base v+15) high.toNat
  have scratch : Scratch v z m := by
    intro k area cursor
    unfold z OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]
    exact same k area
  have entered : Active domain v r pc a := by
    refine ⟨?_, active.machine, active.dest, active.kind, active.reader⟩
    unfold r highArgs
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have live : Active domain v u pc z := by
    apply entered.keep keep
    intro k lo hi
    unfold z OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  have result := code.status rv u
  have one : highStatus rv u 11 = 1 := by
    change rv.plus (u 10) 0 = 1
    rw [ok]; rfl
  dsimp only at result
  rw [one, if_neg (by decide)] at result
  have read := done.then_tail leaf.toImage (by decide) result
  let t := highValue rv (highStatus rv u) high.toNat
  have ready : Active domain v t pc z := by
    apply live.keep _ (fun _ _ _ => rfl)
    unfold t highValue highStatus
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have step : Link.AtPC text domain s (fuel+4+12+3+3)
      (if 16 ≤ high.toNat then product+200 else product+26) t z := by
    apply read.then_segment leaf.toImage (by decide)
    rw [code.select, show highStatus rv u 2 = base v from live.sp,
      show rv.plus (base v) 15 = base v+15 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) stored ?_
    dsimp only
    rw [show highValue rv (highStatus rv u) high.toNat 12 = 15 from rfl]
    by_cases bad : 16 ≤ high.toNat
    · rw [if_pos (by omega : 15 < high.toNat), if_pos bad]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (by omega : ¬ 15 < high.toNat), if_neg bad]
    exact Link.Reaches.tail _ _ _ _
  refine ⟨z, scratch, ?_⟩
  split
  · rename_i bad
    rw [if_pos bad] at step
    exact ready.toFrame.answer code.toLayout leaf.toImage step rfl
  rename_i good
  rw [if_neg good] at step
  exact ⟨_, _, ready, tail, stored, step⟩

theorem EntryCode.readDestination (code : EntryCode (loadLinked text 0) product byte)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel product v m)
    (stack : Stack domain v pc) (op : v 12 = kind.toNat)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (if kind = 12 then high::bs else bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    ∃ a, Scratch v a m ∧
      if 16 ≤ destination kind high then PolicyOp.Answer text domain s v pc a false
      else ∃ n w, Active domain v w pc a ∧ OperandReader (v 11) p len a bs ∧
        readLE a 1 (base v+15) = destination kind high ∧
        Link.AtPC text domain s n (balancePC product kind) w a := by
  obtain ⟨w, a, active, same, tag, start⟩ := code.initialize leaf.toImage hit stack op
  have cursor := input.keep (fun i lo => same i (by omega))
  unfold destination balancePC
  by_cases acc : kind = 12
  · simp only [if_pos acc] at start cursor ⊢
    exact code.read leaf start active same header above wire cursor apart
  simp only [if_neg acc] at start cursor ⊢
  refine ⟨a, fun i area _ => same i area, ?_⟩
  rw [if_neg (show ¬ 16 ≤ kind.toNat%16 by omega)]
  exact ⟨_, w, active, cursor, tag, start⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
