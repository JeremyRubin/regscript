import ExecShaExpand

/-! Assemble exactly sixteen big-endian input words from the full pending block. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {buf : Bytes}

abbrev octet (buf : Bytes) (p : Nat) := buf[p]?.getD 0

def First (buf : Bytes) (ws : Array UInt32) :=
  ∀ i, i < 16 → read ws i = Sha256Frame.bigWord (octet buf (4 * i))
    (octet buf (4 * i+1)) (octet buf (4 * i+2)) (octet buf (4 * i+3))

theorem first_schedule (buf : Bytes) : First buf (schedule (block buf 0) 64) := by
  intro i h
  rw [schedule_prefix _ (n := 16) (by omega) (by decide), schedule_initial]
  rw [read, Array.getElem?_eq_getElem (by simp [h]), Option.getD_some]
  change (block buf 0)[i] = _
  simp only [block, Sha256Frame.blockWords, Vector.getElem_ofFn,
    List.getElem?_toArray, Nat.mul_zero, Nat.zero_add]

theorem word.byte (x : UInt8) : Sha.word x.toNat = x.toUInt32 := by
  apply UInt32.toNat.inj
  simp [Sha.word]

theorem bigWord_eq (x0 x1 x2 x3 : UInt8) :
    rv.low (rv.join (rv.join (rv.left x1.toNat 16) (rv.left x0.toNat 24))
      (rv.join (rv.left x2.toNat 8) x3.toNat)) =
    (Sha256Frame.bigWord x0 x1 x2 x3).toNat := by
  simp (disch := decide) only [word.low, word.join, word.left, word.byte,
    show Sha.word 16 = 16 from rfl, show Sha.word 24 = 24 from rfl,
    show Sha.word 8 = 8 from rfl, Sha256Frame.bigWord]
  rw [UInt32.or_comm (x1.toUInt32 <<< 16)]
  simp only [UInt32.or_assoc]

private theorem word_kept (op : Alu) (w : Registers) (x y z d : Nat) :
    Kept w (wordRegs op w x y z d) := by
  unfold wordRegs
  iterate 12 refine Kept.put ?_ _ _ (by decide)
  exact Kept.refl _

theorem Code.fillWords (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+47) w m) (frame : Space domain sp ctx)
    (correct : First buf ws) (size : buf.length = 64)
    (src : SourceOp.Borrow domain m (ctx+32) buf)
    (top : i < 16) (table : Table m sp ws i)
    (data : w 11 = sp+72+4 * i) (stop : w 22 = sp+136)
    (ptr : w 12 = ctx+35+4 * i) :
    ∃ n t a, Kept w t ∧ Table a sp ws 16 ∧ Beyond sp a m ∧
      Link.AtPC text domain s n (start+61) t a := by
  suffices ∀ n, i+n = 16 → ∃ n t a, Kept w t ∧ Table a sp ws 16 ∧ Beyond sp a m ∧
      Link.AtPC text domain s n (start+61) t a from this (16 - i) (by omega)
  intro remaining eq
  induction remaining generalizing i w m fuel with
  | zero => omega
  | succ remaining ih =>
    have := frame.above
    have := frame.room
    let x := octet buf (4 * i)
    let y := octet buf (4 * i+1)
    let z := octet buf (4 * i+2)
    let d := octet buf (4 * i+3)
    let t := wordRegs rv w x.toNat y.toNat z.toNat d.toNat
    let a := storeLE m 4 (sp+72+4 * i) (read ws i).toNat
    have saved : Kept w t := word_kept _ _ _ _ _ _
    have addr : rv.plus (w 11) 4 = sp+72+4*(i+1) := by
      rw [data]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have get (j : Nat) (h : j < 64) :
        readLE m 1 (ctx+32+j) = (octet buf j).toNat := by
      apply src.bytes
      rw [octet, List.getElem?_eq_getElem (by omega)]
      rfl
    have next : Link.AtPC text domain s (fuel+14)
        (if i+1 < 16 then start+47 else start+61) t a := by
      apply hit.then_segment image (by decide)
      rw [code.word, addr, stop, ptr, data,
        show rv.plus (ctx+35+4 * i) (2^64-3) = ctx+32+4 * i by simp only [rv,add]; omega,
        show rv.plus (ctx+35+4 * i) (2^64-2) = ctx+32+(4 * i+1) by simp only [rv,add]; omega,
        show rv.plus (ctx+35+4 * i) (2^64-1) = ctx+32+(4 * i+2) by simp only [rv,add]; omega,
        show rv.plus (ctx+35+4 * i) 0 = ctx+32+(4 * i+3) by simp only [rv,add]; omega,
        show rv.plus (sp+72+4 * i) 0 = sp+72+4 * i from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun j lo hi => src.mapped j (by omega) (by omega))
        (get (4 * i) (by omega)) ?_
      refine Link.Reaches.load (fun j lo hi => src.mapped j (by omega) (by omega))
        (get (4 * i+1) (by omega)) ?_
      refine Link.Reaches.load (fun j lo hi => src.mapped j (by omega) (by omega))
        (get (4 * i+2) (by omega)) ?_
      refine Link.Reaches.load (fun j lo hi => src.mapped j (by omega) (by omega))
        (get (4 * i+3) (by omega)) ?_
      dsimp only
      rw [bigWord_eq, ← correct _ top]
      refine Link.Reaches.store rfl ?_
      by_cases more : i+1 < 16
      · rw [if_pos (show sp+72+4*(i+1) ≠ sp+136 by omega), if_pos more]
        exact Link.Reaches.tail _ _ _ _
      rw [if_neg (show ¬ (sp+72+4*(i+1) ≠ sp+136) by omega), if_neg more]
      exact Link.Reaches.tail _ _ _ _
    obtain ⟨tab, same⟩ := table.store (by omega)
    by_cases more : i+1 < 16
    · rw [if_pos more] at next
      have ptr' : t 12 = ctx+35+4*(i+1) := by
        rw [show t 12 = rv.plus (w 12) 4 from rfl, ptr]
        exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
      obtain ⟨n, u, b, kept, tab', same', exit⟩ :=
        ih next (src.keep (fun j lo hi => same j (by omega))) more tab addr
          ((saved 22 (by decide)).trans stop) ptr' (by omega)
      exact ⟨n, u, b, saved.trans kept, tab', same'.trans same, exit⟩
    rw [if_neg more] at next
    rw [show i+1 = 16 by omega] at tab
    exact ⟨_, t, a, saved, tab, same, next⟩

theorem Code.makeTable (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+44) w m) (frame : Space domain sp ctx)
    (size : buf.length = 64) (src : SourceOp.Borrow domain m (ctx+32) buf)
    (stack : w 2 = sp) (data : w 22 = sp+136) (stop : w 23 = sp+328)
    (ptr : readLE m 8 sp = ctx+35) (firstWords : First buf ws) (expanded : Expands ws) :
    ∃ n t a, Kept w t ∧ Table a sp ws 64 ∧
      Beyond sp a (storeLE m 8 (sp+64) (w 11)) ∧ Link.AtPC text domain s n (start+91) t a := by
  have := frame.above
  have := frame.room
  let t := blockRegs rv w (ctx+35)
  let a := storeLE m 8 (sp+64) (w 11)
  have saved : Kept w t := by
    unfold t blockRegs
    iterate 2 refine Kept.put ?_ _ _ (by decide)
    exact Kept.refl _
  have next : Link.AtPC text domain s (fuel+3) (start+47) t a := by
    apply hit.then_segment image (by decide)
    rw [code.block, stack, show rv.plus sp 64 = sp+64 from Nat.mod_eq_of_lt (by omega),
      show rv.plus sp 0 = sp from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl ?_
    exact Link.Reaches.load (fun j lo hi => frame.stack j lo (by omega))
      ((Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ptr) (.tail _ _ _ _)
  have first : t 11 = sp+72+4*0 := by
    rw [show t 11 = rv.plus (w 2) 72 from rfl, stack]
    exact Nat.mod_eq_of_lt (by omega)
  have src' := src.keep (a := a) (fun j lo hi => store_outside _ _ _ _ _ (by omega))
  obtain ⟨n, u, b, kept, tab, same, exit⟩ := code.fillWords image next frame
    firstWords size src' (show 0 < 16 by decide) (by intro j h; omega)
    first data rfl
  have now := saved.trans kept
  obtain ⟨n', v, z, kept', tab', same', exit'⟩ := code.expandTable image exit frame
    expanded tab ((now 2 (by decide)).trans stack) ((now 22 (by decide)).trans data)
      ((now 23 (by decide)).trans stop)
  exact ⟨n', v, z, now.trans kept', tab', same'.trans same, exit'⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
