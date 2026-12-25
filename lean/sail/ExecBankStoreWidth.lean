import ExecBankStoreFrame

/-! Decode the length layout before saving the caller. A fixed
  slot rejects short values and every layout rejects long values. -/
namespace RegScript.RV64.SailProof.BankStore

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open PushOp

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM} {v w t : Registers}
  {start fuel pc pool row ptr len n first count arena lengths fwd i dest : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8}

structure Args (v : Registers) (pool row fwd ptr len : Nat) : Prop where
  poolPtr : v 10 = pool
  bankPtr : v 11 = row
  logical : v 12 = fwd
  data : v 13 = ptr
  size : v 14 = len

def testWidth (op : Alu) (w : Registers) :=
  let t := put w 17 (op.left (w 17) 32)
  let t := put t 17 (op.right (t 17) 32)
  let t := put t 5 (op.ltU (t 17) (w 14))
  let t := put t 17 (op.xor (w 14) (t 17))
  let t := put t 17 (op.ltU 0 (t 17))
  let t := put t 17 (op.mask (w 16) (t 17))
  put t 8 (op.join (t 5) (t 17))

structure WidthCode (code : List Insn) (start : Nat) : Prop where
  lengths : ∀ op w, runSegment code op 2 start w =
    .read 8 (op.plus (w 10) 1560) fun p =>
      if p = 0 then .tail (address (start+5)) (put w 15 p)
      else .tail (address (start+2)) (put w 15 p)
  table : ∀ op w, runSegment code op 3 (start+2) w =
    .read 4 (op.plus (w 11) 16) fun width =>
      .tail (address (start+9)) (put (put w 17 (op.signed 32 width)) 16 (op.plus 0 0))
  inline : ∀ op w, runSegment code op 4 (start+5) w =
    .read 4 (op.plus (w 11) 16) fun width =>
    .read 4 (op.plus (w 11) 20) fun stride =>
      let t := put (put w 17 (op.signed 32 width)) 16 (op.signed 32 stride)
      let t := put t 16 (op.xor (t 16) (t 17))
      .tail (address (start+9)) (put t 16 (op.ltU (t 16) 1))
  test : ∀ op w, runSegment code op 8 (start+12) w =
    let t := testWidth op w
    if t 8 ≠ 0 then .tail (address (start+51)) t else .tail (address (start+20)) t

structure Checked (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (pool row fwd ptr len lengths : Nat) (b : ReleaseDirectory.Bank) : Prop
    extends Frame domain v w pc m where
  ok : w 8 = 0
  args : Args w pool row fwd ptr len
  table : w 15 = lengths
  fixedEq : w 16 = fixedWidth lengths b

private theorem xorZero (i j : Nat) : rv.xor i j = 0 ↔ i = j := by
  change (i ^^^ j) = 0 ↔ _
  constructor
  · intro h
    have also := congrArg (fun x => x ^^^ j) h
    simpa [Nat.xor_assoc] using also
  rintro rfl
  exact Nat.xor_self _

theorem WidthCode.mode (code : WidthCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start v m)
    (args : Args v pool row fwd ptr len)
    (memory : Pool domain m pool n) (table : readLE m 8 (pool+1560) = lengths)
    (data : SourceOp.Row domain m row arena b first count) :
    ∃ f w, Preserved v w ∧ Args w pool row fwd ptr len ∧ w 15 = lengths ∧
      w 16 = fixedWidth lengths b ∧ w 17 = b.width ∧
      Link.AtPC text domain s f (start+9) w m := by
  have := memory.room
  have := data.room
  have width : b.width < 1024 := Nat.mod_lt _ (by decide)
  have sign : rv.signed 32 b.width = b.width := if_pos (by omega)
  have size : rv.plus (v 11) 16 = row+16 := by rw [args.bankPtr]; exact Nat.mod_eq_of_lt (by omega)
  have mapped : Mapped domain 4 (row+16) := fun i lo hi => data.mapped i (by omega) (by omega)
  have loaded : Link.AtPC text domain s (fuel+2) (if lengths = 0 then start+5 else start+2)
      (put v 15 lengths) m := by
    apply hit.then_segment image (by decide)
    rw [code.lengths, args.poolPtr,
      show rv.plus pool 1560 = pool+1560 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => memory.mapped i (by omega) (by omega)) table ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases absent : lengths = 0
  · rw [if_pos absent] at loaded
    have := data.limit
    have := Nat.mul_le_mul_right b.stride (show 1 ≤ b.capacity from Nat.le_trans
      (Nat.succ_le_succ (Nat.zero_le _)) data.cursor)
    have stride : rv.signed 32 b.stride = b.stride := if_pos (by omega)
    have test : rv.ltU (rv.xor b.stride b.width) 1 = fixedWidth lengths b := by
      change (if rv.xor b.stride b.width < 1 then 1 else 0) = _
      simp only [fixedWidth, absent, true_and, Nat.lt_one_iff, xorZero]
    let r := put (put (put (put v 15 lengths) 17 b.width) 16 b.stride) 16 (rv.xor b.stride b.width)
    refine ⟨fuel+2+4, put r 16 (fixedWidth lengths b), ?_,
      ⟨args.poolPtr,args.bankPtr,args.logical,args.data,args.size⟩, rfl, rfl, rfl, ?_⟩
    · unfold r
      iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .put_reg _ _ _ rfl
    apply loaded.then_segment image (by decide)
    rw [code.inline, show put v 15 lengths 11 = v 11 from rfl, size, args.bankPtr,
      show rv.plus row 20 = row+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load mapped data.width (.load
      (fun i lo hi => data.mapped i (by omega) (by omega)) data.stride ?_)
    dsimp only
    rw [sign, stride]
    change Link.Reaches _ (.tail _ (put r 16 (rv.ltU (rv.xor b.stride b.width) 1))) _ _
    rw [test]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg absent] at loaded
  refine ⟨fuel+2+3, put (put (put v 15 lengths) 17 b.width) 16 0, ?_,
    ⟨args.poolPtr,args.bankPtr,args.logical,args.data,args.size⟩, rfl,
    by change 0 = _; simp [fixedWidth, absent], rfl, ?_⟩
  · iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  apply loaded.then_segment image (by decide)
  rw [code.table, show put v 15 lengths 11 = v 11 from rfl, size]
  refine Link.Reaches.load mapped data.width ?_
  rw [sign]
  exact Link.Reaches.tail _ _ _ _

private theorem testWidth.bit (width : w 17 = b.width) (lenEq : w 14 = len)
    (mode : w 16 = fixedWidth lengths b) :
    testWidth rv w 8 = if Accepts lengths b len then 0 else 1 := by
  have small : b.width < 1024 := Nat.mod_lt _ (by decide)
  have trunc : rv.right (rv.left b.width 32) 32 = b.width := by
    simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have mismatch : 0 < rv.xor len b.width ↔ len ≠ b.width := by
    rw [Nat.pos_iff_ne_zero, ne_eq, xorZero]
  change rv.join (rv.ltU (rv.right (rv.left (w 17) 32) 32) (w 14))
    (rv.mask (w 16) (rv.ltU 0 (rv.xor (w 14) (rv.right (rv.left (w 17) 32) 32)))) = _
  rw [width, lenEq, mode, trunc]
  change (if b.width < len then 1 else 0) |||
    (fixedWidth lengths b &&& (if 0 < rv.xor len b.width then 1 else 0)) = _
  simp only [mismatch]
  by_cases large : b.width < len
  · have short := Nat.not_le.mpr large
    have ne := Nat.ne_of_gt large
    simp only [if_pos large, if_pos ne, Accepts, short, false_and, ↓reduceIte, fixedWidth]
    split <;> rfl
  have valid := Nat.le_of_not_lt large
  by_cases equal : len = b.width <;> simp only [if_neg large, Accepts, valid, equal, true_and,
    fixedWidth] <;> split <;> simp_all

private theorem testWidth.frame (frame : Frame domain v w pc m) (op : Alu) :
    Frame domain v (testWidth op w) pc m := by
  unfold testWidth
  iterate 7 refine Frame.write ?_ _ _ (by decide)
  exact frame

theorem WidthCode.check (code : WidthCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (stack : Stack domain v pc) (args : Args v pool row fwd ptr len)
    (memory : Pool domain m pool n) (table : readLE m 8 (pool+1560) = lengths)
    (data : SourceOp.Row domain m row arena b first count) :
    if Accepts lengths b len then
      ∃ t f, Checked domain v t pc (saved v m) pool row fwd ptr len lengths b ∧
        Link.AtPC text domain s f (start+20) t (saved v m)
    else Batch.CallResult text domain s v pc (saved v m) false := by
  obtain ⟨_, w, same, fields, ptrEq, fixedEq, width, loaded⟩ :=
    code.mode image hit args memory table data
  obtain ⟨frame, next⟩ := layout.save image loaded stack same
  let u := put w 2 (base v)
  have test := code.test rv u
  have bit := testWidth.bit (w := u) width fields.size fixedEq
  have live := testWidth.frame frame rv
  split
  · rename_i ok
    rw [if_pos ok] at bit
    rw [if_neg (fun ne => ne bit)] at test
    exact ⟨_, _, ⟨live, bit, ⟨fields.poolPtr, fields.bankPtr, fields.logical, fields.data, fields.size⟩,
      ptrEq, fixedEq⟩, next.then_tail image (by decide) test⟩
  rename_i bad
  rw [if_neg bad] at bit
  rw [if_pos (by omega)] at test
  exact layout.finish live image (next.then_tail image (by decide) test) (ok := false) bit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankStore
