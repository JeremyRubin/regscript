import ExecShaResumeCore

/-! The segment cursor points at a descriptor's length. Framing reserves eight bytes before testing the payload against the remaining count. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

structure Cursor (domain : Nat → Prop) (v w : Registers) (pc sp : Nat) (base m : RAM)
    (st : Extensions.StreamingSha.State) (framed : Bool) (table n : Nat) : Prop
    extends Live domain v w pc sp base m st where
  flags : w 8 = framed.toNat
  count : w 9 = n
  mask : w 18 = 2^61-8
  pending : w 19 = sp+104
  small : w 20 = 9
  slot : w 22 = table+8

theorem Cursor.set (cur : Cursor domain v w pc sp base m st framed table n) (i x : Nat)
    (ok : volatile i = true ∨ i = 1 ∨ i = 21) :
    Cursor domain v (put w i x) pc sp base m st framed table n := by
  have allowed : volatile i = true ∨ i ∈ slots.map Prod.fst := by
    rcases ok with h|h|h
    · exact .inl h
    all_goals subst i; decide
  refine ⟨cur.toLive.put i x allowed,(if_neg ?_).trans cur.flags,(if_neg ?_).trans cur.count,
    (if_neg ?_).trans cur.mask,(if_neg ?_).trans cur.pending,(if_neg ?_).trans cur.small,
    (if_neg ?_).trans cur.slot⟩ <;> rintro rfl <;> simp [volatile] at ok

theorem Cursor.keep {after : Extensions.StreamingSha.State}
    (cur : Cursor domain v w pc sp base m st framed table n)
    (live : Live domain v t pc sp base a after) (regs : Preserved w t) :
    Cursor domain v t pc sp base a after framed table n :=
  ⟨live,(regs 8 rfl).trans cur.flags,(regs 9 rfl).trans cur.count,
    (regs 18 rfl).trans cur.mask,(regs 19 rfl).trans cur.pending,
    (regs 20 rfl).trans cur.small,(regs 22 rfl).trans cur.slot⟩

theorem Code.enterTable (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+159) w m)
    (live : Live domain v w pc sp base m st)
    (flags : w 8 = framed.toNat) (count : w 9 = n) (pending : w 19 = sp+104)
    (limit : v 12+8 < 2^64) :
    ∃ t, Cursor domain v t pc sp base m st framed (v 12) n ∧
      Link.AtPC text domain s (fuel+5) (start+164) t m := by
  let t := tableRegs rv w (v 12)
  have active : Live domain v t pc sp base m st := by
    unfold t tableRegs
    iterate 5 refine Live.put ?_ _ _ (by decide)
    exact live
  have threshold : rv.right (rv.plus 0 (2^64-57)) 3 = 2^61-8 := by decide
  have slot : rv.plus (v 12) 8 = v 12+8 := Nat.mod_eq_of_lt limit
  have fields (op : Alu) (w : Registers) (x : Nat) :
      let z := tableRegs op w x
      z 8 = w 8 ∧ z 9 = w 9 ∧ z 18 = op.right (op.plus 0 (2^64-57)) 3 ∧
      z 19 = w 19 ∧ z 20 = op.plus 0 9 ∧ z 22 = op.plus x 8 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨f,c,b,p,k,s⟩ := fields rv w (v 12)
  refine ⟨t,⟨active,f.trans flags,c.trans count,b.trans threshold,p.trans pending,
    k,s.trans slot⟩,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.table,live.ptr,live.stack.addr (by decide)]
  exact Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega))
    live.params.table (.tail _ _ _ _)

private theorem remaining (n : Nat) (ok : n < 2^61) :
    rv.plus (rv.minus (2^61-8) n) 8 = 2^61-n := by
  change (((2^61-8+2^64-n)%2^64+8)%2^64) = _
  rw [Nat.mod_add_mod,show 2^61-8+2^64-n+8 = 2^61-n+2^64 by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem enough (n : Nat) (ok : n+8 < 2^61) :
    rv.minus (2^61-8) n = 2^61-(n+8) := by
  change (2^61-8+2^64-n)%2^64 = _
  rw [show 2^61-8+2^64-n = 2^61-(n+8)+2^64 by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem Code.roomLeft (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+164) w m)
    (cur : Cursor domain v w pc sp base m st framed table n) (ok : valid st) :
    ∃ t, Cursor domain v t pc sp base m st framed table n ∧
      t 10 = 2^61-st.count ∧ (st.count+8 < 2^61 → t 21 = 2^61-(st.count+8)) ∧
      Link.AtPC text domain s (fuel+4) (if framed then start+168 else start+191) t m := by
  let t := roomRegs rv w st.count
  have active : Cursor domain v t pc sp base m st framed table n := by
    unfold t roomRegs
    iterate 3 refine Cursor.set ?_ _ _ (by decide)
    exact cur
  have fields (op : Alu) (w : Registers) (x : Nat) :
      roomRegs op w x 10 = op.plus (op.minus (w 18) x) 8 ∧
      roomRegs op w x 21 = op.minus (w 18) x := ⟨rfl,rfl⟩
  obtain ⟨room,free⟩ := fields rv w st.count
  rw [cur.mask] at room free
  refine ⟨t,active,room.trans (remaining _ ok.1),fun h => free.trans (enough _ h),?_⟩
  apply hit.then_segment image (by decide)
  rw [code.room,cur.ptr,cur.stack.addr (by decide)]
  refine Link.Reaches.load (fun j lo hi => cur.stack.here j (by omega) (by omega))
    cur.state.count ?_
  dsimp only
  rw [cur.flags]
  cases framed <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
