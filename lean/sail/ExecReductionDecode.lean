import ExecReductionReadVector

/-! REDUCE disallows a long encoding of the three-bit L1 flags
  with a five-bit pivot. Both routes resolve the left source only
  after the complete canonical encoding has been read. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionRead

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel byte source p len : Nat}
  {x y l r flags : UInt8} {rest extra : List UInt8} {ok : Bool}

theorem invoke (code : ReductionRead (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+398) w m)
    (active : ByteCaller domain v w pc m) (room : v 10+352 ≤ 2^64)
    (sel : rv.mask (w 10) 127 = l.toNat) :
    ∃ u n, ByteCaller domain v u pc m ∧ u 10 = v 10 ∧ u 12 = base v+8 ∧
      SourceOp.Args u (start+403) l ∧ Link.AtPC text domain s n source u m := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := put (put (put w 11 l.toNat) 12 (base v+8)) 10 (v 10)
  have args := code.leftArgs rv w
  rw [active.sp, active.machine, sel,
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (active.stack.fits _)] at args
  have call := (hit.then_tail image (by decide) args).then_tail image
    (by decide) (Replay.direct_call code.leftCall _)
  refine ⟨put t 1 (address (start+403)), _, ?_, rfl, rfl, ⟨rfl, code.leftRoom, rfl, room, ?_⟩, call⟩
  · unfold t
    iterate 4 refine ByteCaller.temp ?_ _ _ (by decide)
    exact active
  change base v+8+16 ≤ 2^64
  omega

private theorem full (code : ReductionRead (loadLinked text 0) start byte source)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+54) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (left : readLE m 1 (base v+1583) = x.toNat) (tag : ¬x ≥ 128)
    (pivot : readLE m 1 (base v+1559) = y.toNat)
    (mode : readLE m 1 (base v+1558) = flags.toNat) :
    if decide (y ≥ 32 ∨ flags ≥ 8) then ∃ u n, ByteCaller domain v u pc m ∧
      rv.mask (u 10) 127 = x.toNat ∧ Link.AtPC text domain s n (start+398) u m
    else PolicyOp.Answer text domain s v pc m false := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := put (put w 10 flags.toNat) 11 (rv.plus 0 7)
  have held : ByteCaller domain v t pc m := (active.temp 10 _ (by decide)).temp 11 _ (by decide)
  have first : Link.AtPC text domain s (fuel+3) (if flags ≥ 8 then start+60 else start+57) t m := by
    apply hit.then_segment image (by decide)
    rw [code.modeTest, active.sp,
      show rv.plus (base v) 1558 = base v+1558 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) mode ?_
    simp only [show (rv.plus 0 7 < flags.toNat) = (flags ≥ 8) from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have proceed {q : Registers} {n : Nat} (ready : ByteCaller domain v q pc m)
      (next : Link.AtPC text domain s n (start+60) q m) :
      ∃ u k, ByteCaller domain v u pc m ∧ rv.mask (u 10) 127 = x.toNat ∧
        Link.AtPC text domain s k (start+398) u m := by
    refine ⟨_, n+2, ready.temp 10 x.toNat (by decide), ?_, ?_⟩
    · exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 7).trans
        (Nat.mod_eq_of_lt (Nat.lt_of_not_ge tag))
    apply next.then_segment image (by decide)
    rw [code.left, ready.sp, show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) left
      (Link.Reaches.tail _ _ _ _)
  by_cases other : flags ≥ 8
  · rw [if_pos other] at first
    rw [if_pos (decide_eq_true (Or.inr other))]
    exact proceed held first
  rw [if_neg other] at first
  let r := put (put t 10 y.toNat) 11 (rv.plus 0 32)
  have live : ByteCaller domain v r pc m := (held.temp 10 _ (by decide)).temp 11 _ (by decide)
  have test : Link.AtPC text domain s (fuel+3+3) (if y < 32 then start+738 else start+60) r m := by
    apply first.then_segment image (by decide)
    rw [code.canonical, held.sp, show rv.plus (base v) 1559 = base v+1559 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) pivot ?_
    simp only [show (y.toNat < rv.plus 0 32) = (y < 32) from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases small : y < 32
  · rw [if_pos small] at test
    have bad : ¬(y ≥ 32 ∨ flags ≥ 8) := not_or.mpr ⟨Nat.not_le.mpr small, other⟩
    rw [if_neg (by simp [bad])]
    exact DigitsCharge.reject byteCode layout image test live.toFrame
  rw [if_neg small] at test
  rw [if_pos (decide_eq_true (show y ≥ 32 ∨ flags ≥ 8 from Or.inl (Nat.le_of_not_gt small)))]
  exact proceed live test

private theorem lhsBits (x : UInt8) :
    (rv.signedKey (rv.signed 8 x.toNat) < rv.signedKey 0 ↔ x ≥ 128) ∧
      rv.mask (rv.signed 8 x.toNat) 127 = (x%128).toNat :=
  (show ∀ i : Fin 256, let b := UInt8.ofFin i
    (rv.signedKey (rv.signed 8 b.toNat) < rv.signedKey 0 ↔ b ≥ 128) ∧
      rv.mask (rv.signed 8 b.toNat) 127 = (b%128).toNat by decide +kernel) x.toFin

theorem decode (code : ReductionRead (loadLinked text 0) start byte source)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+47) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (above : v 2 ≤ v 11) (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m (extra++rest))
    (left : readLE m 1 (base v+1583) = x.toNat)
    (pair : readLE m 1 (base v+1559) = y.toNat)
    (form : ReductionEncoding x y extra l r flags ok) :
    ∃ a, (∀ i, i ≠ base v+1558 → i ≠ base v+1559 → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) ∧
      OperandReader (v 11) p len a rest ∧ readLE a 1 (base v+1559) = r.toNat ∧
      readLE a 1 (base v+1558) = flags.toNat ∧
      if ok then ∃ u n, ByteCaller domain v u pc a ∧ rv.mask (u 10) 127 = l.toNat ∧
        Link.AtPC text domain s n (start+398) u a
      else PolicyOp.Answer text domain s v pc a false := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := put w 10 (rv.signed 8 x.toNat)
  have frame : ByteCaller domain v t pc m := active.temp 10 _ (by decide)
  have next : Link.AtPC text domain s (fuel+2) (if x ≥ 128 then start+393 else start+49) t m := by
    apply hit.then_segment leaf.toImage (by decide)
    rw [code.format, active.sp, show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) left ?_
    change Link.Reaches domain (if rv.signedKey (rv.signed 8 x.toNat) < rv.signedKey 0
      then _ else _) _ _
    simp only [(lhsBits x).1]
    split <;> exact Link.Reaches.tail _ _ _ _
  cases form with
  | short tag =>
    rw [if_pos tag] at next
    let a := storeLE (storeLE m 1 (base v+1558) (y%8).toNat) 1 (base v+1559) (y/8).toNat
    have kept (i : Nat) (mode : i ≠ base v+1558) (src : i ≠ base v+1559) : a i = m i :=
      (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))
    refine ⟨a, fun i h o _ => kept i h o, input.keep (fun i _ => kept i (by omega) (by omega)),
      read_store _ _ _ _ (y/8).toNat_lt,
      (read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ (y%8).toNat_lt), ?_⟩
    let u := put (put (put t 11 y.toNat) 12 (rv.mask y.toNat 7)) 11 (rv.right y.toNat 3)
    have live : ByteCaller domain v u pc m := ((frame.temp 11 _ (by decide)).temp
      12 _ (by decide)).temp 11 _ (by decide)
    have held : ByteCaller domain v u pc a :=
      ⟨live.keep (fun _ _ => rfl) (fun i lo _ => kept i (by omega) (by omega)),
        live.machine, live.dest, live.reader⟩
    refine ⟨u, fuel+2+5, held, (lhsBits x).2, ?_⟩
    apply next.then_segment leaf.toImage (by decide)
    rw [code.compact, frame.sp,
      show rv.plus (base v) 1559 = base v+1559 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 1558 = base v+1558 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) pair ?_
    have fields : rv.byte (rv.mask y.toNat 7) = (y%8).toNat ∧
        rv.byte (rv.right y.toNat 3) = (y/8).toNat :=
      (show ∀ i : Fin 256, let b := UInt8.ofFin i
        rv.byte (rv.mask b.toNat 7) = (b%8).toNat ∧
        rv.byte (rv.right b.toNat 3) = (b/8).toNat by decide +kernel) y.toFin
    exact Link.Reaches.store fields.1 (Link.Reaches.store fields.2 (Link.Reaches.tail _ _ _ _))
  | long flags tag =>
    rw [if_neg tag] at next
    let a := readRAM v 1558 len (flags::rest) m
    obtain ⟨q, held, loaded⟩ := code.flag.run leaf next frame (by decide) above header (fun _ => wire) input
    have after := code.valid q
    rw [show q 10 = 1 from held.result, if_neg (by decide)] at after
    have high : readLE a 1 (base v+1583) = x.toNat :=
      (read_same _ _ (fun i lo hi => readRAM.keep _ (by omega) (by omega))).trans left
    have low : readLE a 1 (base v+1559) = y.toNat :=
      (read_same _ _ (fun i lo hi => readRAM.keep _ (by omega) (by omega))).trans pair
    refine ⟨a, fun i o _ c => readRAM.keep i o c, readRAM.tail input (by omega) (by omega),
      low, readRAM.value, ?_⟩
    exact code.full byteCode layout leaf.toImage (loaded.then_tail leaf.toImage (by decide) after)
      held.toByteCaller mapped high tag low readRAM.value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionRead
