import Zstd.Sequence.CopyDispatchRun

/-! Only RLE dispatch reads the source byte here. The byte comes from
    the pre-dispatch memory because the source avoids both spills. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {start fuel base pos n src dst value stack : Nat}

private theorem copyFill.values (op : Alu) (w : Registers) (link src value bits dst : Nat) :
    let r := put (copyFill op (put w 11 (op.plus 0 1)) src value bits dst) 1 link
    r 1 = link ∧ r 10 = dst ∧ r 11 = value ∧ r 12 = op.right bits 32 ∧
    ∀ i, i ∉ [1,10,11,12] → r i = w i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [copyFill,put,free,↓reduceIte]

private theorem restoreSize (bits n : Nat) (eq : bits = n * 2^32) :
    rv.right bits 32 = n := by
  change bits >>> 32 = _
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem CopyDispatchCode.prepareFill {bits : Nat} (code : CopyDispatchCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1225) w m)
    (rle : w 10 = 1) (sp : w 2 = stack) (top : stack+108 < 2^64)
    (mapped : Mapped domain 108 stack) (source : readLE m 8 (stack+96) = src)
    (byte : Mapped domain 1 src) (read : readLE m 1 src = value)
    (size : readLE m 8 (stack+32) = bits) (eq : bits = n * 2^32)
     (dest : readLE m 8 (stack+24) = dst)
    (room : dst+n ≤ 2^64) (output : Mapped domain n dst) :
    ∃ r, Link.FillCall domain r (start+1234) ∧ r 10 = dst ∧ r 11 = value ∧ r 12 = n ∧
      (∀ i, i ∉ [1,10,11,12] → r i = w i) ∧ Link.AtPC text domain s (fuel+9) 49153 r m := by
  have branch := code.rle rv w
  dsimp only at branch
  rw [rle,show put w 11 (rv.plus 0 1) 11 = 1 from rfl,if_neg (by simp)] at branch
  have run := hit.then_tail image (by decide) branch
  let t := put w 11 (rv.plus 0 1)
  let p := copyFill rv t src value bits dst
  have fit : src < 2^64 := source ▸ read_fits m 8 _
  have load : Link.AtPC text domain s (fuel+2+5) (start+1232) p m := by
    apply run.then_segment image (by decide)
    rw [code.fill,show put w 11 (rv.plus 0 1) 2 = stack from sp,
      show rv.plus stack 96 = stack+96 from Nat.mod_eq_of_lt (by omega),
      show rv.plus stack 32 = stack+32 from Nat.mod_eq_of_lt (by omega),
      show rv.plus stack 24 = stack+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) source ?_
    rw [show rv.plus src 0 = src from Nat.mod_eq_of_lt fit]
    exact Link.Reaches.load byte read
      (Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) size
        (Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) dest
          (Link.Reaches.tail _ _ _ _)))
  have call := load.then_tail image (by decide) (Replay.direct_call code.memset _)
  obtain ⟨link,target,b,len,keep⟩ :=
    copyFill.values rv w (address (start+1234)) src value bits dst
  rw [restoreSize _ _ eq] at len
  refine ⟨_,⟨link,?_,?_⟩,target,b,len,keep,call⟩
  · rw [target,len]; exact room
  rw [target,len]; exact output

theorem CopyDispatchCode.fillRun (code : CopyDispatchCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1214) w m)
    (h : CopyDispatchInput domain w m base pos n) (live : n ≠ 0)
    (kind : readLE m 4 (w 2+104) = 1) (source : readLE m 8 (w 2+96) = src)
    (byte : Mapped domain 1 src) (away : src < w 2+24 ∨ w 2+40 ≤ src)
    (room : base+pos+n ≤ 2^64) (output : Mapped domain n (base+pos)) :
    ∃ r, Link.FillCall domain r (start+1234) ∧ r 10 = base+pos ∧
      r 11 = (m src).toNat ∧ r 12 = n ∧ (∀ i, i ∉ [1,10,11,12] → r i = w i) ∧
      Link.AtPC text domain s (fuel+20) 49153 r (copyDispatchRAM m (w 2) n (base+pos)) := by
  obtain ⟨t,one,_,keep,test⟩ := code.select image hit h live kind (by decide)
  rw [if_neg (by decide)] at test
  have read : readLE (copyDispatchRAM m (w 2) n (base+pos)) 1 src = (m src).toNat := by
    simp only [readLE,copyDispatchRAM.outside _ _ _ _ _ away,Nat.mul_zero,Nat.add_zero]
  obtain ⟨r,call,dst,b,len,same,done⟩ := code.prepareFill image test one (keep 2 (by decide))
    h.top h.stack ((copyDispatchRAM.source _ _ _ _).trans source) byte read
    (copyDispatchRAM.count _ _ _ h.small) rfl (copyDispatchRAM.destination _ _ _ h.fits) room output
  refine ⟨r,call,dst,b,len,?_,done⟩
  intro i free
  refine (same i free).trans (keep i ?_)
  simp at free
  simp
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
