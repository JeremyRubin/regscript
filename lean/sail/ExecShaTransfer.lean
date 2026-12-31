import ExecShaCursor

/-! Select the largest chunk that fits and arrange a disjoint memcpy into pending bytes. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {u : Registers} {p pc n k : Nat} {st : Extensions.StreamingSha.State} {xs ys : Bytes}

def chunkSize (st : Extensions.StreamingSha.State) (n : Nat) :=
  min (64-st.pending.length) n

theorem Code.chunk (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+30) w m) (live : Live domain v w pc sp ctx m p n st) :
    ∃ f t, Cursor domain v t pc sp ctx m p n ∧ t 19 = chunkSize st n ∧
      t 20 = st.pending.length ∧ Link.AtPC text domain s f (start+34) t m := by
  have := live.state.used
  have := hit.fits 8 (by decide)
  have used : rv.mask (w 11) 63 = st.pending.length := by
    rw [live.count, live.state.used]
    exact Nat.and_two_pow_sub_one_eq_mod st.count 6
  have free : rv.minus (w 24) (rv.mask (w 11) 63) = 64-st.pending.length := by
    rw [live.full, used]
    change (64 + 2^64 - st.pending.length) % 2^64 = _
    rw [show 64+2^64-st.pending.length = 64-st.pending.length+2^64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let t := amountRegs rv w
  have saved : Cursor domain v t pc sp ctx m p n := by
    unfold t amountRegs
    iterate 2 refine Cursor.set ?_ _ _ (by decide)
    exact live.toCursor
  have fields (op : Alu) :
      let v := amountRegs op w
      v 19 = op.minus (w 24) (op.mask (w 11) 63) ∧ v 20 = op.mask (w 11) 63 :=
    ⟨rfl,rfl⟩
  obtain ⟨room,prior⟩ := fields rv
  have next : Link.AtPC text domain s (fuel+3)
      (if 64-st.pending.length < n then start+34 else start+33) t m := by
    apply hit.then_segment image (by decide)
    rw [code.amount]
    dsimp only
    rw [free,live.remaining]
    split <;> exact Link.Reaches.tail _ _ _ _
  unfold chunkSize
  split at next
  · rename_i small
    rw [Nat.min_eq_left (Nat.le_of_lt small)]
    exact ⟨_,t,saved,room.trans free,prior.trans used,next⟩
  rename_i small
  rw [Nat.min_eq_right (by omega)]
  have count : rv.plus (t 8) 0 = n := by
    rw [saved.remaining]
    exact Nat.mod_eq_of_lt (by rw [← live.remaining]; exact hit.fits _ (by decide))
  let u := smallerRegs rv t
  have regs (op : Alu) (v : Registers) :
      smallerRegs op v 19 = op.plus (v 8) 0 ∧ smallerRegs op v 20 = v 20 :=
    ⟨rfl,rfl⟩
  obtain ⟨sz,fixed⟩ := regs rv t
  exact ⟨_,u,saved.set 19 (rv.plus (t 8) 0) (by decide),sz.trans count,
    fixed.trans (prior.trans used),
    next.then_tail image (by decide) (code.smaller rv t)⟩

def copyRAM (m : RAM) (ctx p used len : Nat) :=
  Link.moveBytes m (ctx+32+used) p len

theorem copyRAM.keep {used len j : Nat} (fits : used+len ≤ 64)
    (away : j < ctx+32 ∨ ctx+96 ≤ j) : copyRAM m ctx p used len j = m j :=
  if_neg (by omega)

theorem Code.transfer (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+34) w m)
    (cursor : Cursor domain v w pc sp ctx m p n) (qty : w 19 = xs.length)
    (prior : w 20 + xs.length ≤ 64) (src : SourceOp.Borrow domain m p xs)
    (safe : Separate sp ctx p xs.length)
    {post : Cpu → Prop}
    (resume : ∀ back t, Ready back t (ptr (start+39)) →
      Covers back (copyRAM m ctx p (w 20) xs.length) domain →
      Cursor domain v t pc sp ctx (copyRAM m ctx p (w 20) xs.length) p n →
      t 19 = xs.length → t 20 = w 20 →
      Link.ThroughMemory text domain post back) : Link.ThroughMemory text domain post s := by
  have := src.room
  have := cursor.space.above
  have := cursor.space.room
  unfold Separate at safe
  let t := copyRegs rv w
  let u := put t 1 (address (start+39))
  have held : Cursor domain v u pc sp ctx m p n := by
    unfold u t copyRegs
    iterate 4 refine Cursor.set ?_ _ _ (by decide)
    exact cursor
  have dest : u 10 = ctx+32+w 20 := by
    change rv.plus (w 21) (w 20) = _
    rw [cursor.buffer]
    exact Nat.mod_eq_of_lt (by omega)
  have source : u 11 = p := by
    change rv.plus (w 9) 0 = _
    rw [cursor.source]
    exact Nat.mod_eq_of_lt (by omega)
  have len : u 12 = xs.length := by
    change rv.plus (w 19) 0 = _
    rw [qty]
    exact Nat.mod_eq_of_lt (by omega)
  have call : Link.AtPC text domain s (fuel+3+2) 49152 u m :=
    (hit.then_tail image (by decide) (code.copy rv _)).then_tail image (by decide)
      (Replay.direct_call code.copyCall _)
  have abi : Link.CopyCall domain u (start+39) :=
    ⟨⟨rfl,by omega,fun j lo hi => cursor.space.state j (by omega) (by omega),
      by omega,fun j lo hi => src.mapped j (by omega) (by omega)⟩,by omega⟩
  refine .copy call abi ?_
  intro back r ready cover regs
  rw [dest,source,len] at cover
  exact resume back r ready cover
    (held.restore regs (fun j lo hi => copyRAM.keep prior (by omega)))
    ((regs 19 (by decide) rfl).trans qty) (regs 20 (by decide) rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
