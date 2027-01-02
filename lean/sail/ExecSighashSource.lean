import ExecSighashDebit

/-! The low nibble selects a register. Selector 15 rejects. A valid descriptor
  must have length one before the flag byte can be dereferenced. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {text : List Nat} {pc start source byte fuel len p : Nat} {operand flag : UInt8}
  {rest : Bytes} {work : Work}

variable {xs : Bytes} {sel : UInt8}

theorem FlagCode.invoke (code : FlagCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+350) w m)
    (active : ByteCaller domain v w pc m) (room : v 10+352 ≤ 2^64) (reg : rv.mask (w 20) 15 = sel.toNat)
    (mode : Unpositioned w operand) :
    ∃ u n, ByteCaller domain v u pc m ∧ u 10 = v 10 ∧ u 12 = base v+528 ∧
      SourceOp.Args u (start+355) sel ∧ Unpositioned u operand ∧
      Link.AtPC text domain s n source u m := by
  have next := hit.then_tail image (by decide) (code.args rv w)
  have jump := next.then_tail image (by decide) (Replay.direct_call code.call _)
  let t := put (put (put (put w 11 (rv.mask (w 20) 15)) 12 (rv.plus (w 2) 528)) 10 (rv.plus (w 8) 0)) 1 (address (start+355))
  have := active.stack.top
  have := active.stack.fits 2
  have machine : t 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have out : t 12 = base v+528 := by
    change rv.plus (w 2) 528 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨t,_,?_,machine,out,⟨rfl,code.room,reg,by omega,by omega⟩,mode,jump⟩
  · unfold t
    iterate 4 refine ByteCaller.temp ?_ _ _ (by decide)
    exact active

private theorem FlagCode.loaded (code : FlagCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+359) w m)
    (active : ByteCaller domain v w pc m) (table : Mapped domain 16 (base v+528))
    (mode : Unpositioned w operand)
    (ptr : readLE m 8 (base v+528) = p) (value : SourceOp.Borrow domain m p [flag]) :
    ∃ u n, ByteCaller domain v u pc m ∧ rv.mask (u 11) 255 = flag.toNat ∧ Unpositioned u operand ∧
      Link.AtPC text domain s n (start+366) u m := by
  have := active.stack.top
  have := active.stack.fits 2
  have := value.room
  refine ⟨put (put w 10 p) 11 flag.toNat,fuel+3,
    (active.temp _ _ (by decide)).temp _ _ (by decide),
    (Nat.and_two_pow_sub_one_eq_mod flag.toNat 8).trans (Nat.mod_eq_of_lt flag.toNat_lt),mode,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.flag,active.sp,show rv.plus (base v) 528 = base v+528 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => table i lo (by omega)) ptr ?_
  rw [show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load value.mapped (value.bytes 0 _ rfl) (.tail _ _ _ _)

def single : Bytes → Option UInt8
  | [b] => some b
  | _ => none

theorem FlagCode.returned (code : FlagCode (loadLinked text 0) start source)
    (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (active : ByteCaller domain v w pc m) (table : Mapped domain 16 (base v+528))
    (mode : Unpositioned w operand) (out : w 12 = base v+528)
    (back : SourceOp.Back text domain s w (start+355) 1 (SourceOp.output w p xs.length m))
    (value : SourceOp.Borrow domain (SourceOp.output w p xs.length m) p xs) :
    let a := SourceOp.output w p xs.length m
    match single xs with
    | none => PolicyOp.Answer text domain s v pc a false
    | some b => ∃ u n, ByteCaller domain v u pc a ∧ rv.mask (u 11) 255 = b.toNat ∧
        Unpositioned u operand ∧
        Link.AtPC text domain s n (start+366) u a := by
  obtain ⟨n,t,held,ok,hit⟩ := back
  let a := SourceOp.output w p xs.length m
  have live : ByteCaller domain v t pc a :=
    ⟨active.toFrame.keep held (fun i lo hi => SourceOp.output.keep (by omega)),
      (held 8 rfl).trans active.machine,(held 9 rfl).trans active.dest,
      (held 18 rfl).trans active.reader⟩
  have test := code.status t
  rw [if_neg (by omega : t 10 ≠ 0)] at test
  have next := hit.then_tail image (by decide) test
  have := live.stack.top
  have := live.stack.fits 2
  have := value.room
  obtain ⟨ptr,size⟩ := SourceOp.output.fields (v := w) (m := m)
    (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
  rw [out] at ptr size
  let u := put (put t 10 xs.length) 11 (rv.plus 0 1)
  have ready : ByteCaller domain v u pc a :=
    (live.temp 10 _ (by decide)).temp 11 _ (by decide)
  have step : Link.AtPC text domain s (n+1+3)
      (if xs.length ≠ 1 then start+738 else start+359) u a := by
    apply next.then_segment image (by decide)
    rw [code.size,live.sp,
      show rv.plus (base v) 536 = base v+536 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => table i (by omega) (by omega)) size ?_
    dsimp only
    rw [show put (put t 10 xs.length) 11 (rv.plus 0 1) 11 = 1 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases bad : xs.length ≠ 1
  · rw [if_pos bad] at step
    have empty : single xs = none := by
      cases xs with
      | nil => rfl
      | cons x tail => cases tail <;> first | rfl | exact False.elim (bad rfl)
    rw [empty]
    exact abort bytes layout image step ready
  rw [if_neg bad] at step
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
  have keep : Unpositioned t operand := by
    unfold Unpositioned
    rw [held 21 rfl,held 20 rfl]
    exact mode
  exact code.loaded image step ready table keep ptr value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
