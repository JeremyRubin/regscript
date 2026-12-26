import CellWriteShadowCall

/-! On any ABI-preserving memmove return, recover the machine
  pointer from s4 and reload its deque pointer before joining the
  same length store as the empty-span case. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

theorem Fixed.ofRestores (same : Restores w t) : Fixed w t :=
  fun i quiet outside => same i (by rintro rfl; exact outside (by decide)) quiet

theorem AtMove.reload (call : AtMove domain v w pc m cell machine index p n shadow)
    (code : ShadowCode (loadLinked text 0) cell) (image : Link.Image text)
    (data : Shadow domain v m machine d shadow dirty)
    (small : index < 15) (bound : n ≤ 520)
    (ready : Ready s t (SailProof.ptr (cell+28))) (same : Restores w t)
    (mem : Covers s (Link.moveBytes m (payload shadow index) p n) domain) :
    let a := Link.moveBytes m (payload shadow index) p n
    ∃ u, ShadowReady domain v u pc a d index n shadow ∧
      Link.AtPC text domain s 3 (cell+31) u a := by
  have destination := data.slotRegion small bound
  have frame := (call.toFrame.move (.ofRestores same)).keep
    (destination.keepMove (m := m) (src := p))
  have pool := (data.moved (p := p) small bound).1
  have := pool.room
  have machinePtr := (same 20 (by decide) rfl).trans call.target
  have len := (same 19 (by decide) rfl).trans call.len
  have reg := (same 18 (by decide) rfl).trans call.reg
  have fixed (op : Alu) : Fixed t (put (resumeArgs op t 18 19) 14 d) :=
    (((Fixed.refl t).put 11 _ (by decide)).put 13 _ (by decide)).put 14 _ (by decide)
  refine ⟨_, ⟨frame.move (fixed rv), ?_, ?_, rfl,
    (same 8 (by decide) rfl).trans call.bit, (same 9 (by decide) rfl).trans call.ptr⟩, ?_⟩
  · change rv.plus (t 19) 0 = n
    rw [len]; exact Nat.mod_eq_of_lt (by omega)
  · change rv.plus (t 18) 0 = index
    rw [reg]; exact Nat.mod_eq_of_lt (by omega)
  apply image.segment (by decide) ready mem
  rw [code.reload, machinePtr,
    show rv.plus machine 344 = machine+344 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load pool.mapped pool.value (Link.Reaches.tail _ _ _ _)

def Wrote (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc : Nat) (a : RAM)
    (s : Cpu) := ∃ fuel t, Preserved v t ∧ t 10 = 1 ∧ Link.AtPC text domain s fuel pc t a

theorem AtMove.resume (call : AtMove domain v w pc m cell machine index p n shadow)
    (code : ShadowCode (loadLinked text 0) cell) (layout : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel 49154 w m)
    (data : Shadow domain v m machine d shadow dirty)
    (small : index < 15) (bound : n ≤ 520) :
    Link.ThroughMoves text domain (Wrote text domain v pc (shadowRAM m d shadow index p n dirty)) s := by
  refine .call hit call.abi ?_
  intro back t ready ram same
  rw [call.destination, call.source, call.size] at ram
  obtain ⟨_, active, step⟩ := call.reload code image data small bound ready same ram
  obtain ⟨_, held, success, done⟩ := active.finish code layout image step small bound data.storage
    (data.moved small bound).2 data.separate
  exact .done ⟨_, _, held, success, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
