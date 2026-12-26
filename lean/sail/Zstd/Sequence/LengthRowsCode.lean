import Zstd.Sequence.OffsetCode

/-! The length rows come from the LL and ML tables. The saved states
    select four-byte entries with their symbol in the third byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def lengthRegs (op : Alu) (w : Registers) (ll ml lit matchLen : Nat) :=
  let x := op.left ll 32
  let y := op.left ml 32
  let r := put (put (put (put w 13 ll) 13 x) 14 ml) 14 y
  let r := put (put r 13 (op.right x 30)) 14 (op.right y 30)
  let r := put (put r 14 (offsetRow op ml (w 16))) 16 matchLen
  put (put r 15 (offsetRow op ll (w 9))) 13 lit

def LengthRowsCode (code : List Insn) (start : Nat) : Prop :=
  ∀ op w, runSegment code op 10 (start+1011) w =
    .read 8 (op.plus (w 2) 72) fun ll =>
    .read 8 (op.plus (w 2) 64) fun ml =>
    .read 1 (op.plus (offsetRow op ml (w 16)) 2) fun matchLen =>
    .read 1 (op.plus (offsetRow op ll (w 9)) 2) fun lit =>
      .tail (address (start+1021)) (lengthRegs op w ll ml lit matchLen)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel start ll ml work : Nat}

private theorem lengthAddress {p base index : Nat} (eq : p = base)
    (small : index < 512) (fits : base+2048 < 2^64) :
    offsetRow rv index p = base+4 * index ∧
      rv.plus (offsetRow rv index p) 2 = base+4 * index+2 := by
  have row : offsetRow rv index p = base+4 * index := by
    change add p (slli index 32 >>> 30) = _
    rw [eq,add,slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    omega
  exact ⟨row,by rw [row]; exact Nat.mod_eq_of_lt (by omega)⟩

theorem LengthRowsCode.run (code : LengthRowsCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1011) w m)
    (stack : w 2+80 < 2^64) (llSlot : Mapped domain 8 (w 2+72))
    (llState : readLE m 8 (w 2+72) = ll) (mlSlot : Mapped domain 8 (w 2+64))
    (mlState : readLE m 8 (w 2+64) = ml) (llSmall : ll < 512) (mlSmall : ml < 512)
    (llBase : w 9 = work) (mlBase : w 16 = work+3072)
    (fits : work+5120 < 2^64) (table : Mapped domain 5120 work) :
    ∃ r, r 13 = readLE m 1 (work+4*ll+2) ∧ r 14 = work+3072+4*ml ∧ r 15 = work+4*ll ∧
      r 16 = readLE m 1 (work+3072+4*ml+2) ∧
      (∀ i, i ∉ [13,14,15,16] → r i = w i) ∧
      Link.AtPC text domain s (fuel+10) (start+1021) r m := by
  obtain ⟨lit,litByte⟩ := lengthAddress llBase llSmall (by omega)
  obtain ⟨matchLen,matchByte⟩ := lengthAddress mlBase mlSmall fits
  let x := readLE m 1 (work+4*ll+2)
  let y := readLE m 1 (work+3072+4*ml+2)
  refine ⟨lengthRegs rv w ll ml x y,rfl,matchLen,lit,rfl,?_,?_⟩
  · intro i free
    simp at free
    simp only [lengthRegs,put,free,↓reduceIte]
  apply hit.then_segment image (by decide)
  rw [code rv w,show rv.plus (w 2) 72 = w 2+72 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 2) 64 = w 2+64 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load llSlot llState (Link.Reaches.load mlSlot mlState ?_)
  rw [matchByte]
  refine Link.Reaches.load (fun i lo hi => table i (by omega) (by omega))
    (show readLE m 1 _ = y from rfl) ?_
  rw [litByte]
  exact Link.Reaches.load (fun i lo hi => table i (by omega) (by omega))
    (show readLE m 1 _ = x from rfl) (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
