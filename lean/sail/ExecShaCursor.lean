import ExecShaFrame

/-! The input cursor and immutable frame fields survive both memcpy and one block compression. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {u : Registers} {p pc n k : Nat} {st : Extensions.StreamingSha.State} {xs ys : Bytes}

structure Cursor (domain : Nat → Prop) (v w : Registers) (pc sp ctx : Nat)
    (m : RAM) (p n : Nat) : Prop extends Frame domain v w pc sp ctx m where
  remaining : w 8 = n
  source : w 9 = p
  context : w 18 = ctx
  buffer : w 21 = ctx+32
  first : w 22 = sp+136
  stop : w 23 = sp+328
  full : w 24 = 64
  readPtr : readLE m 8 sp = ctx+35
  ptr : readLE m 8 (sp+8) = ctx+32

theorem Cursor.change (cursor : Cursor domain v w pc sp ctx m p n)
    (frame : Frame domain v t pc sp ctx a) (regs : Kept w t)
    (buf : t 21 = ctx+32) (top : t 24 = 64)
    (same : ∀ i, sp ≤ i → i < sp+16 → a i = m i) : Cursor domain v t pc sp ctx a p n :=
  ⟨frame,(regs 8 (by decide)).trans cursor.remaining,(regs 9 (by decide)).trans cursor.source,
    (regs 18 (by decide)).trans cursor.context,buf,(regs 22 (by decide)).trans cursor.first,
    (regs 23 (by decide)).trans cursor.stop,top,
    (read_same _ _ (fun j lo hi => same j lo (by omega))).trans cursor.readPtr,
    (read_same _ _ (fun j lo hi => same j (by omega) (by omega))).trans cursor.ptr⟩

theorem Cursor.restore (cursor : Cursor domain v w pc sp ctx m p n)
    (regs : Restores w t) (same : ∀ i, sp ≤ i → i < sp+432 → a i = m i) :
    Cursor domain v t pc sp ctx a p n := by
  refine cursor.change (cursor.toFrame.preserved regs (fun j lo hi => same j (by omega) hi)) ?_
    ((regs 21 (by decide) rfl).trans cursor.buffer) ((regs 24 (by decide) rfl).trans cursor.full)
    (fun j lo hi => same j lo (by omega))
  intro j live
  simp [Static] at live
  apply regs j (by omega)
  simp [volatile]
  omega

theorem Cursor.set (cursor : Cursor domain v w pc sp ctx m p n) (i x : Nat)
    (ok : volatile i = true ∨ i = 1 ∨ i = 19 ∨ i = 20) :
    Cursor domain v (put w i x) pc sp ctx m p n := by
  have allowed : volatile i = true ∨ i ∈ slots.map Prod.fst := by
    rcases ok with h|h|h|h
    · exact .inl h
    all_goals subst i; decide
  refine ⟨cursor.toFrame.put i x allowed, (if_neg ?_).trans cursor.remaining,
    (if_neg ?_).trans cursor.source,(if_neg ?_).trans cursor.context,
    (if_neg ?_).trans cursor.buffer,(if_neg ?_).trans cursor.first,
    (if_neg ?_).trans cursor.stop,(if_neg ?_).trans cursor.full,cursor.readPtr,cursor.ptr⟩ <;>
    rintro rfl <;> simp [volatile] at ok

private theorem advance_fields (op : Alu) (w : Registers) :
    let t := advanceRegs op w
    t 8 = op.minus (w 8) (w 19) ∧ t 9 = op.plus (w 9) (w 19) ∧ t 18 = w 18 ∧
    t 21 = w 21 ∧ t 22 = w 22 ∧ t 23 = w 23 ∧ t 24 = w 24 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Cursor.bump (cursor : Cursor domain v w pc sp ctx m p n)
    (count : k ≤ n) (room : p+n < 2^64) (qty : w 19 = k) :
    Cursor domain v (advanceRegs rv w) pc sp ctx m (p+k) (n-k) := by
  have len : rv.minus (w 8) (w 19) = n-k := by
    rw [cursor.remaining,qty]
    change (n + 2^64 - k) % 2^64 = _
    rw [show n+2^64-k = n-k+2^64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have ptr : rv.plus (w 9) (w 19) = p+k := by
    rw [cursor.source,qty]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨l,r,c,b,f,s,h⟩ := advance_fields rv w
  refine ⟨?_,l.trans len,r.trans ptr,c.trans cursor.context,b.trans cursor.buffer,
    f.trans cursor.first,s.trans cursor.stop,h.trans cursor.full,cursor.readPtr,cursor.ptr⟩
  unfold advanceRegs
  iterate 2 refine Frame.put ?_ _ _ (by decide)
  exact cursor.toFrame

structure Live (domain : Nat → Prop) (v w : Registers) (pc sp ctx : Nat)
    (m : RAM) (p n : Nat) (st : Extensions.StreamingSha.State) : Prop
    extends Cursor domain v w pc sp ctx m p n where
  constants : Constants domain m
  state : Context domain m ctx st
  count : w 11 = st.count

def saved (v : Registers) (sp : Nat) (m : RAM) := applyStores (Spill.saves v sp slots) m

theorem saved.keep {k : Nat} (away : k < sp+328 ∨ sp+432 ≤ k) :
    saved v sp m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  omega

theorem Code.save (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+1) v m) (args : Args domain v pc m sp ctx p st xs) :
    let w := put v 2 sp
    Frame domain v w pc sp ctx (saved v sp m) ∧
      Link.AtPC text domain s (fuel+14) (start+15) w (saved v sp m) := by
  have := args.space.above
  have := args.space.room
  have reg : rv.plus (v 2) (2^64-432) = sp := by
    rw [args.stack]
    simp only [rv,add]
    omega
  refine ⟨⟨args.space,args.link,args.stack,rfl,fun i _ ne _ => if_neg ne,
    hit.saved (size := 432) (by decide) (fun x h => (slots.inside x h).2) (by decide)⟩,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.push]
  dsimp only
  rw [reg]
  exact Link.Reaches.save (size := 432) (by omega) (fun x h => (slots.inside x h).2)
    (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
