import ExecBankLoadSite

/-! Materialize the descriptor of the current register at +8/+16
  without disturbing the bank operation's spill area. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel pc pool row ptr len n first count arena lengths workspace width reg id age : Nat}

variable {entry ret : Nat}

private theorem ReadCellCode.choose (code : ReadCellCode (loadLinked text 0) entry)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel entry w m)
    (input : EditSource domain v m pool workspace width reg len) (machine : w 10 = v 10)
    (dst : w 11 = reg) (output : w 12 = base v+8) (room : base v+8 < 2^64) :
    ∃ f t, Preserved w t ∧ t 10 = v 10 ∧ t 11 = reg ∧ t 13 = base v+8 ∧ t 14 = pool ∧
      Link.AtPC text domain s f (if BankOp.dirty m pool reg then entry+6 else entry+20) t m := by
  have := input.machine
  have := input.room
  let flags := readLE m 2 (pool+1874)
  let t := bitRegs rv w pool flags
  have bit : t 15 = (BankOp.dirty m pool reg).toNat := by
    change rv.mask (rv.shift flags (w 11)) 1 = (BankOp.dirty m pool reg).toNat
    rw [dst]; exact input.mask
  have out : t 13 = base v+8 := by
    change rv.plus (w 12) 0 = _
    rw [output]; exact Nat.mod_eq_of_lt room
  refine ⟨fuel+6,t,?_,machine,dst,out,rfl,?_⟩
  · unfold t bitRegs
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  apply hit.then_segment image (by decide)
  rw [code.select, machine, show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load input.mapped input.pointer ?_
  rw [show rv.plus pool 1874 = pool+1874 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load input.flags (show readLE m 2 (pool+1874) = flags from rfl) ?_
  change Link.Reaches _ (if t 15 = 0 then _ else _) _ _
  rw [bit]
  cases BankOp.dirty m pool reg <;> exact Link.Reaches.tail _ _ _ _

private theorem shadowOutputs (op : Alu) (w : Registers) (shadow len : Nat) :
    let r := shadowIndex op 10 11 12 w shadow
    let t := shadowValue op 10 12 11 r len
    r 11 = op.plus shadow (op.right (op.left (w 11) 32) 31) ∧
    t 10 = op.plus (op.plus shadow (op.plus (op.right (op.left (w 11) 32) 23)
      (op.right (op.left (w 11) 32) 29))) 30 ∧ t 11 = len ∧ t 13 = w 13 ∧ Preserved w t := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold shadowValue shadowIndex
  iterate 9 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem ReadCellCode.readShadow (code : ReadCellCode (loadLinked text 0) entry)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (entry+6) w m)
    (slot : ShadowSlot domain m pool reg len) (small : reg < 15)
    (deque : w 14 = pool) (dst : w 11 = reg) (output : w 13 = base v+8)
    (room : base v+16 < 2^64) (link : w 1 = address ret) (fits : address ret < 2^64) :
    ∃ f t, Preserved w t ∧ t 10 = 1 ∧ Link.AtPC text domain s f ret t
      (span v m (CellWrite.payload (pool+2376) reg) len) := by
  have := slot.room
  let r := shadowIndex rv 10 11 12 w (pool+2376)
  let t := shadowValue rv 10 12 11 r len
  obtain ⟨idx, ptr, size, buf, kept⟩ := shadowOutputs rv w (pool+2376) len
  obtain ⟨offset, payload⟩ := slot.address small
  have addr : rv.plus (r 11) 0 = pool+2376+2*reg := by
    unfold r; rw [idx,dst]; exact offset
  have value : t 10 = CellWrite.payload (pool+2376) reg := by
    unfold t r; rw [ptr,dst]; exact payload
  refine ⟨fuel+14,put t 10 1,kept.trans (.put_reg _ _ _ rfl),rfl,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.shadow,deque,show rv.plus pool 1864 = pool+1864 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load slot.mapped slot.pointer ?_
  change Link.Reaches _ (.read 2 (rv.plus (r 11) 0) _) _ _
  rw [addr]
  refine Link.Reaches.load (fun i lo hi => slot.lengths i (by omega) (by omega)) slot.size ?_
  dsimp only
  change t 13 = _ at buf
  change t 11 = _ at size
  have saved : t 1 = w 1 := kept 1 rfl
  change Link.Reaches _ (.write 8 (rv.plus (t 13) 0) (t 10)
    (.write 8 (rv.plus (t 13) 8) (t 11)
      (dispatch _ (jalrTarget (t 1) 0) _ _))) _ _
  rw [buf,output,value,size,saved,link,
    target_aligned fits (by unfold address origin; omega),dispatch_zero,
    show rv.plus (base v+8) 0 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v+8) 8 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (.tail _ _ _ _))

theorem ReadCellCode.read (code : ReadCellCode (loadLinked text 0) entry)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel entry w m)
    (input : EditSource domain v m pool workspace width reg len)
    (machine : w 10 = v 10) (dst : w 11 = reg) (output : w 12 = base v+8)
    (room : base v+16 < 2^64) (link : w 1 = address ret) (fits : address ret < 2^64) :
    ∃ f t, Preserved w t ∧ t 10 = 1 ∧ Link.AtPC text domain s f ret t
      (span v m (selected m pool workspace width reg) len) := by
  obtain ⟨cost,_,held,mach,idx,out,deques,next⟩ := code.choose image hit input machine dst output (by omega)
  have slot := input.slot
  unfold Slot at slot
  unfold selected
  by_cases flag : BankOp.dirty m pool reg
  · rw [if_pos flag] at slot next ⊢
    obtain ⟨n,t,same,status,back⟩ := code.readShadow image next slot input.index deques idx out room
      ((held 1 rfl).trans link) fits
    exact ⟨n,t,held.trans same,status,back⟩
  rw [if_neg flag] at slot next ⊢
  obtain ⟨r,same,_,buf,_,src,size,step⟩ := LoadSite.replace.clean image next (code.cell rv _)
    mach (by have := input.machine; omega) idx input.index input.data slot.1 slot.2
  have dstBuf := buf.trans out
  change r 11 = _ at src
  change r 12 = _ at size
  have saved := held.trans same
  refine ⟨cost+14+4,put r 10 1,saved.trans (.put_reg _ _ _ rfl),rfl,?_⟩
  apply step.then_segment image (by decide)
  rw [code.publish,dstBuf,src,size,saved 1 rfl,link,
    target_aligned fits (by unfold address origin; omega),dispatch_zero,
    show rv.plus (base v+8) 0 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v+8) 8 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
