import ExecReadStreamCode
import ExecJoinBitsReadLength
import VerifierTake

/-! The stream reader lives in Machine, separate from the program
  reader. A successful take updates its cursor and the local span. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace ReadStream

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel take writer p pos left width : Nat}
  {n : UInt8} {stream : List UInt8}

abbrev after (v : Registers) (m : RAM) (p pos width left : Nat) :=
  Take.after m (v 10+40) (base v+528) p pos width left

theorem outside (i : Nat) (localSpan : i < base v+528 ∨ base v+544 ≤ i)
    (cursor : i < v 10+56 ∨ v 10+64 ≤ i) :
    after v m p pos width left i = m i :=
  Take.outside _ _ _ _ _ _ _ _ cursor (.inr localSpan)

theorem cursor (size : readLE m 8 (v 10+48) = pos+left) (ok : width ≤ left) :
    readLE (after v m p pos width left) 8 (v 10+56) = pos+width := by
  have fits : pos+left < 2^64 := size ▸ read_fits m 8 _
  exact Take.cursor m (v 10+40) (base v+528) p fits ok

theorem test (code : ReadStream (loadLinked text 0) start take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+175) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (sizeByte : readLE m 1 (base v+8) = width) :
    Link.AtPC text domain s (fuel+2) (if width = 0 then start+688 else start+177)
      (put w 11 width) m := by
  have := active.stack.top
  have := active.stack.fits 2
  apply hit.then_segment image (by decide)
  rw [code.count, active.sp,
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) sizeByte ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem invoke (code : ReadStream (loadLinked text 0) start take)
    (leaf : Link.Leaf text take rsTakeBytes) (hit : Link.AtPC text domain s fuel (start+177) w m)
    (active : ByteCaller domain v w pc m) (count : w 11 = width)
    (header : Mapped domain 24 (v 10+40)) (room : v 10+352 ≤ 2^64) (above : v 2 ≤ v 10)
    (pointer : readLE m 8 (v 10+40) = p) (size : readLE m 8 (v 10+48) = pos+left)
    (idx : readLE m 8 (v 10+56) = pos) :
    let a := after v m p pos width left
    ∃ u k, ByteCaller domain v u pc a ∧ u 10 = (if width ≤ left then 1 else 0) ∧
      Link.AtPC text domain s k (start+181) u a := by
  have image := leaf.toImage
  have next := hit.then_tail image (by decide) (code.args rv w)
  have call := next.then_tail image (by decide) (Replay.direct_call code.call _)
  let t := put (put (put w 10 (rv.plus (w 8) 40)) 12 (rv.plus (w 2) 528)) 1 (address (start+181))
  have live : ByteCaller domain v t pc m :=
    ((active.temp 10 _ (by decide)).temp 12 _ (by decide)).temp 1 _ (by decide)
  have := active.stack.top
  have rd : t 10 = v 10+40 := by
    change rv.plus (w 8) 40 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (by omega)
  have out : t 12 = base v+528 := by
    change rv.plus (w 2) 528 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have len : t 11 = width := count
  have fits : pos+left < 2^64 := size ▸ read_fits m 8 _
  obtain ⟨_, steps, ready, ram⟩ := call
  obtain ⟨u, saved, ok, cpu, more, result⟩ := verifier_take (r := t) (pc := start+181)
    leaf ready ram rfl (by omega) (by omega) fits (by omega) (by rw [rd]; exact header)
    (data := p) (by rw [rd]; exact pointer) (by rw [rd]; exact size) (by rw [rd]; exact idx)
  rw [len] at ok
  rw [rd, out, len] at result
  exact ⟨u, fuel+2+2+18,
    ⟨live.toFrame.keep saved (fun i lo hi => outside i (by omega) (by omega)),
      (saved 8 rfl).trans live.machine, (saved 9 rfl).trans live.dest, (saved 18 rfl).trans live.reader⟩,
    ok, cpu, steps.append more, result⟩

end ReadStream

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
