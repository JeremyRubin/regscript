import ExecPolicyArithReadCode

/-! Read one selector into the local byte and forward that same
  value to rs_source. Neither call may change the previous number
  in s4, which is live during the second read. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Pair CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel site byte source addr p len : Nat}
  {sel kind l r : UInt8} {bs : Bytes} {work : Work} {x y : Option Bytes}

def taggedRAM (v : Registers) (len : Nat) (sel : UInt8) (bs : Bytes) (m : RAM) :=
  storeLE (OperandReader.advance (v 11) len (sel::bs) 1 m) 1 (base v+560) sel.toNat

theorem ReadCode.tag (code : ReadCode (loadLinked text 0) policy site byte source)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel site w m)
    (active : Active domain v w pc m) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (input : OperandReader (v 11) p len m (sel::bs)) :
    let z := taggedRAM v len sel bs m
    ∃ u, Active domain v u pc z ∧ u 20 = w 20 ∧ OperandReader (v 11) p len z bs ∧
      readLE z 1 (base v+560) = sel.toNat ∧
      Link.AtPC text domain s (fuel+4+12+1) (site+5) u z := by
  have linked := code.setup rv w
  rw [Replay.direct_call code.read] at linked
  let r := put (byteArgs rv w) 1 (address (site+4))
  have start : Link.AtPC text domain s (fuel+4) byte r m :=
    hit.then_tail leaf.toImage (by decide) linked
  have := active.stack.top
  have := active.stack.fits 2
  have rd : r 10 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dst : r 11 = base v+560 := by
    change rv.plus (w 2) 560 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, keep, ok, done, tail, stored⟩ := operand_byte leaf start (pc := site+4)
    rfl rd dst header wire input (by omega) (by omega) (by omega)
  have check := code.valid u
  rw [ok, if_neg (by decide)] at check
  have entered : Active domain v r pc m := by
    refine ⟨?_, active.machine, active.dest, active.kind, active.reader⟩
    unfold r byteArgs
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨u, entered.keep keep ?_, keep 20 rfl, tail, stored,
    done.then_tail leaf.toImage (by decide) check⟩
  intro k lo hi
  unfold taggedRAM OperandReader.advance
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem ReadCode.invoke (code : ReadCode (loadLinked text 0) policy site byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+5) w m)
    (active : Active domain v w pc m) (room : v 10+360 ≤ 2^64)
    (tag : readLE m 1 (base v+560) = sel.toNat) :
    ∃ t, Call domain v t pc (site+5) 16 sel m ∧ t 20 = w 20 ∧
      Link.AtPC text domain s (fuel+5) source t m := by
  let t := put (sourceArgs rv w sel.toNat) 1 (address (site+10))
  have := active.stack.top
  have := active.stack.fits 2
  have machine : t 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have out : t 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have frame : Active domain v t pc m := by
    refine ⟨?_, active.machine, active.dest, active.kind, active.reader⟩
    unfold t sourceArgs
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨t, ⟨frame, ⟨rfl, code.room, rfl, by rw [machine]; exact room,
    by omega⟩, machine, out⟩, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.args, active.sp, show rv.plus (base v) 560 = base v+560 from
    Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) tag ?_
  rw [Replay.direct_call code.call]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
