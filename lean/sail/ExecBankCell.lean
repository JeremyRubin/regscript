import ExecBankCellCode

/-! Materialize the descriptor of the current register at +16/+24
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
    (dst : w 11 = reg) (output : w 12 = base v+16) (room : base v+16 < 2^64) :
    ∃ f t, Preserved w t ∧ t 10 = v 10 ∧ t 11 = reg ∧ t 13 = base v+16 ∧ t 12 = pool ∧
      Link.AtPC text domain s f (if BankOp.dirty m pool reg then entry+7 else entry+21) t m := by
  have := input.machine
  have := input.room
  let r := put (put w 13 (base v+16)) 12 pool
  have first : Link.AtPC text domain s (fuel+3) (entry+3) r m := by
    apply hit.then_segment image (by decide)
    rw [code.select, machine, output,
      show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v+16) 0 = base v+16 from Nat.mod_eq_of_lt room]
    refine Link.Reaches.load input.mapped input.pointer ?_
    change Link.Reaches _ (if pool = 0 then _ else _) _ _
    rw [if_neg input.nonzero]
    exact Link.Reaches.tail _ _ _ _
  let flags := readLE m 2 (pool+1874)
  let t := flagRegs rv r 14 11 flags
  have bit : t 14 = (BankOp.dirty m pool reg).toNat := by
    change rv.mask (rv.shift flags (w 11)) 1 = (BankOp.dirty m pool reg).toNat
    rw [dst]; exact input.mask
  refine ⟨fuel+3+4,t,?_,machine,dst,rfl,rfl,?_⟩
  · unfold t flagRegs r
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  apply first.then_segment image (by decide)
  rw [code.dirty, show r 12 = pool from rfl,
    show rv.plus pool 1874 = pool+1874 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load input.flags (show readLE m 2 (pool+1874) = flags from rfl) ?_
  change Link.Reaches _ (if t 14 = 0 then _ else _) _ _
  rw [bit]
  cases BankOp.dirty m pool reg <;> exact Link.Reaches.tail _ _ _ _

private theorem readOutputs (op : Alu) (w : Registers) (workspace width len : Nat) :
    let t := readBase op w workspace
    let z := readData op t width
    let u := readIndex op z
    let a := put u 12 len
    t 11 = w 11 ∧ t 14 = op.plus 0 15 ∧ t 12 = op.plus workspace 2047 ∧
    u 11 = op.plus workspace (op.right (op.left (w 11) 32) 31) ∧
    a 16 = op.signed 32 width ∧
    a 14 = op.plus (op.plus (op.plus workspace
      (CellWrite.lowWord op (op.mul (op.signed 32 width) (w 11)))) 2047) 2033 ∧
    a 12 = len ∧ a 13 = w 13 ∧ Preserved w a := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  unfold readIndex readData readBase
  iterate 13 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem ReadCellCode.resident (code : ReadCellCode (loadLinked text 0) entry)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (entry+21) w m)
    (input : EditSource domain v m pool workspace width reg len)
    (sizeEq : readLE m 2 (workspace+2016+2*reg) = len) (fit : len ≤ width)
    (machine : w 10 = v 10) (dst : w 11 = reg) (output : w 13 = base v+16) :
    ∃ f t, Preserved w t ∧ t 13 = base v+16 ∧
      t 14 = CellWrite.residentPtr workspace width reg ∧ t 12 = len ∧
      Link.AtPC text domain s f (entry+51) t m := by
  have := input.machine
  have := input.index
  have := input.data.space
  have := input.data.bound
  let r := readBase rv w workspace
  let z := readData rv r width
  let u := readIndex rv z
  let t := put u 12 len
  obtain ⟨idx,limit,hdr,offset,size,addr,n,out,kept⟩ := readOutputs rv w workspace width len
  have ok : r 11 < r 14 := by unfold r; rw [idx,dst,limit]; exact input.index
  have header : rv.plus (r 12) 2009 = workspace+4056 := by
    unfold r; rw [hdr]
    simp only [rv,add]; omega
  have field : rv.plus (u 11) 2016 = workspace+2016+2*reg := by
    unfold u z r; rw [offset,dst]
    simp only [rv,add,slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; omega
  have first : Link.AtPC text domain s (fuel+4) (entry+27) r m := by
    apply hit.then_segment image (by decide)
    rw [code.cell, machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load input.data.machineField input.data.pointer ?_
    change Link.Reaches _ (if r 11 < r 14 then _ else _) _ _
    rw [if_pos ok]
    exact Link.Reaches.tail _ _ _ _
  have next : Link.AtPC text domain s (fuel+4+8) (entry+42) z m := by
    apply first.then_segment image (by decide)
    rw [code.value,header]
    exact Link.Reaches.load (fun i lo hi => input.data.mapped i (by omega) (by omega))
      input.data.size (.tail _ _ _ _)
  refine ⟨fuel+4+8+5,t,kept,out.trans output,addr.trans ?_,n,?_⟩
  · rw [dst]
    let fake := put (put w 9 reg) 18 workspace
    exact (CellWrite.residentRegs.addressOf (w := fake) input.index input.data.bound
      input.data.positive input.data.space rfl rfl).2.1
  apply next.then_segment image (by decide)
  rw [code.length]
  dsimp only
  rw [field]
  refine Link.Reaches.load (fun i lo hi => input.data.mapped i (by omega) (by omega)) sizeEq ?_
  have valid : t 16 ≥ t 12 := by
    unfold t u z r
    rw [size,n,show rv.signed 32 width = width from if_pos (by omega)]
    exact fit
  change Link.Reaches _ (if t 16 ≥ t 12 then _ else _) _ _
  rw [if_pos valid]
  exact Link.Reaches.tail _ _ _ _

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
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (entry+7) w m)
    (slot : ShadowSlot domain m pool reg len) (small : reg < 15)
    (deque : w 12 = pool) (dst : w 11 = reg) (output : w 13 = base v+16)
    (room : base v+24 < 2^64) (link : w 1 = address ret) (fits : address ret < 2^64) :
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
    show rv.plus (base v+16) 0 = base v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v+16) 8 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (.tail _ _ _ _))

theorem ReadCellCode.read (code : ReadCellCode (loadLinked text 0) entry)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel entry w m)
    (input : EditSource domain v m pool workspace width reg len)
    (machine : w 10 = v 10) (dst : w 11 = reg) (output : w 12 = base v+16)
    (room : base v+24 < 2^64) (link : w 1 = address ret) (fits : address ret < 2^64) :
    ∃ f t, Preserved w t ∧ t 10 = 1 ∧ Link.AtPC text domain s f ret t
      (span v m (selected m pool workspace width reg) len) := by
  obtain ⟨_,_,held,mach,idx,out,deques,next⟩ := code.choose image hit input machine dst output (by omega)
  have slot := input.slot
  unfold Slot at slot
  unfold selected
  by_cases flag : BankOp.dirty m pool reg
  · rw [if_pos flag] at slot next ⊢
    obtain ⟨n,t,same,status,back⟩ := code.readShadow image next slot input.index deques idx out room
      ((held 1 rfl).trans link) fits
    exact ⟨n,t,held.trans same,status,back⟩
  rw [if_neg flag] at slot next ⊢
  obtain ⟨n,r,same,buf,src,size,step⟩ := code.resident image next input slot.1 slot.2 mach idx out
  have saved := held.trans same
  refine ⟨n+4,put r 10 1,saved.trans (.put_reg _ _ _ rfl),rfl,?_⟩
  apply step.then_segment image (by decide)
  rw [code.publish,buf,src,size,saved 1 rfl,link,
    target_aligned fits (by unfold address origin; omega),dispatch_zero,
    show rv.plus (base v+16) 0 = base v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v+16) 8 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
