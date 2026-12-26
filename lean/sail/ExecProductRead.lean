import ExecProductReadCode

/-! Each source read preserves the partial product in s4 and s5,
  the mode or saved addend in s3, and the high destination byte. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc product fuel site byte source p len : Nat}
  {sel kind : UInt8} {bs : Bytes} {arg : Operand} {x : Option Bytes}

theorem Context.keep (ctx : Context domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+40 ≤ k → k < v 2 → a k = m k) : Context domain v t pc a :=
  ⟨ctx.toFrame.keep regs same, (regs 9 rfl).trans ctx.machine, (regs 8 rfl).trans ctx.dest,
    (regs 18 rfl).trans ctx.reader⟩

structure Call (domain : Nat → Prop) (v t : Registers) (pc site : Nat)
    (sel : UInt8) (m : RAM) : Prop where
  active : Context domain v t pc m
  args : SourceOp.Args t (site+10) sel
  machine : t 10 = v 10
  out : t 12 = base v+16

def taggedRAM (v : Registers) (len : Nat) (sel : UInt8) (bs : Bytes) (m : RAM) :=
  storeLE (OperandReader.advance (v 11) len (sel::bs) 1 m) 1 (base v+39) sel.toNat

theorem ReadCode.tag (code : ReadCode (loadLinked text 0) product site byte source)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel site w m)
    (active : Context domain v w pc m) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (input : OperandReader (v 11) p len m (sel::bs)) :
    let z := taggedRAM v len sel bs m
    ∃ u, Context domain v u pc z ∧ u 19 = w 19 ∧ u 20 = w 20 ∧ u 21 = w 21 ∧
      OperandReader (v 11) p len z bs ∧
      readLE z 1 (base v+39) = sel.toNat ∧
      Link.AtPC text domain s (fuel+4+12+1) (site+5) u z := by
  have linked := code.setup rv w
  rw [Replay.direct_call code.read] at linked
  let r := put (byteArgs rv w) 1 (address (site+4))
  have start : Link.AtPC text domain s (fuel+4) byte r m :=
    hit.then_tail leaf.toImage (by decide) linked
  have := active.stack.top
  have := active.stack.fits 2
  have rd : r 10 = v 11 := by
    change rv.plus (w 18) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dst : r 11 = base v+39 := by
    change rv.plus (w 2) 39 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, keep, ok, done, tail, stored⟩ := operand_byte leaf start (pc := site+4)
    rfl rd dst header wire input (by omega) (by omega) (by omega)
  have check := code.valid u
  rw [ok, if_neg (by decide)] at check
  have entered : Context domain v r pc m := by
    refine ⟨?_, active.machine, active.dest, active.reader⟩
    unfold r byteArgs
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨u, entered.keep keep ?_, keep 19 rfl, keep 20 rfl, keep 21 rfl, tail, stored,
    done.then_tail leaf.toImage (by decide) check⟩
  intro k lo hi
  unfold taggedRAM OperandReader.advance
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem ReadCode.invoke (code : ReadCode (loadLinked text 0) product site byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+5) w m)
    (active : Context domain v w pc m) (room : v 10+352 ≤ 2^64)
    (tag : readLE m 1 (base v+39) = sel.toNat) :
    ∃ t, Call domain v t pc site sel m ∧ t 19 = w 19 ∧ t 20 = w 20 ∧ t 21 = w 21 ∧
      Link.AtPC text domain s (fuel+5) source t m := by
  let t := put (sourceArgs rv w sel.toNat) 1 (address (site+10))
  have := active.stack.top
  have := active.stack.fits 2
  have machine : t 10 = v 10 := by
    change rv.plus (w 9) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have out : t 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have frame : Context domain v t pc m := by
    refine ⟨?_, active.machine, active.dest, active.reader⟩
    unfold t sourceArgs
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨t, ⟨frame, ⟨rfl, code.room, rfl, by rw [machine]; exact room,
    by omega⟩, machine, out⟩, rfl, rfl, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.args, active.sp, show rv.plus (base v) 39 = base v+39 from
    Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) tag ?_
  rw [Replay.direct_call code.call]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
