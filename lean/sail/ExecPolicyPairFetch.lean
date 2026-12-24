import ExecPolicyPairCode

/-! Each operand call reads its own selector and produces a span
  in one of the two reserved slots of the active policy frame. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel source operand start offset p len : Nat}
  {sel : UInt8} {bs : Bytes}

structure Call (domain : Nat → Prop) (v t : Registers) (pc start offset : Nat)
    (sel : UInt8) (m : RAM) : Prop where
  active : Active domain v t pc m
  args : SourceOp.Args t (start+5) sel
  machine : t 10 = v 10
  out : t 12 = base v+offset

theorem Site.fetch (site : Site (loadLinked text 0) policy operand start offset)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (active : Active domain v w pc m) (space : offset+16 ≤ 576)
    (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (sel::bs)) :
    let a := OperandReader.advance (v 11) len (sel::bs) 1 m
    ∃ t, Call domain v t pc start offset sel a ∧
      Link.AtPC text domain s (fuel+5+3+5+2) source t a := by
  have setup := site.setup rv w
  rw [Replay.direct_call site.target] at setup
  let u := put (args rv w offset) 1 (address (start+5))
  have entered : Link.AtPC text domain s (fuel+5) operand u m :=
    hit.then_tail image (by decide) setup
  have := active.stack.top
  have := active.stack.fits 2
  have out : u 12 = base v+offset := by
    change rv.plus (w 2) offset = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have machine : u 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have rd : u 11 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have frame : Active domain v u pc m := by
    refine ⟨?_, active.machine, active.dest, active.kind, active.reader⟩
    unfold u args
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  obtain ⟨t, kept, current, selector, dest, next⟩ := reader.enter image entered
    (by rw [rd]; exact header) wire (sel := sel) (bs := bs) (by rw [rd]; exact input)
  rw [rd] at next
  have ptr := current.trans machine
  have span := dest.trans out
  refine ⟨t, ⟨frame.keep kept ?_, ⟨kept 1 rfl, site.room, selector,
    by rw [ptr]; exact room, by omega⟩, ptr, span⟩, next⟩
  exact fun k lo hi => store_outside _ _ _ _ _ (by omega)

theorem Site.failure (site : Site (loadLinked text 0) policy operand start offset)
    (verify : VerifyCode (loadLinked text 0) policy operand)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (call : Call domain v t pc start offset sel m)
    (read : SourceOp.Reads text domain s t (start+5) m none) :
    Answer text domain s v pc m false := by
  obtain ⟨_, w, kept, zero, hit⟩ := read
  have test := site.status w
  rw [if_pos zero] at test
  exact verify.abort layout image (hit.then_tail image (by decide) test)
    (call.active.toFrame.keep kept (fun _ _ _ => rfl))

structure Span (domain : Nat → Prop) (v : Registers) (m : RAM) (offset p : Nat)
    (xs : Bytes) : Prop where
  pointer : readLE m 8 (base v+offset) = p
  size : readLE m 8 (base v+offset+8) = xs.length
  value : SourceOp.Borrow domain m p xs
  clear : SourceOp.MeterClear (v 10) p xs.length

theorem Site.success (site : Site (loadLinked text 0) policy operand start offset)
    (image : Link.Image text) (call : Call domain v t pc start offset sel m)
    (space : offset+16 ≤ 576)
    (back : SourceOp.Back text domain s t (start+5) 1 (SourceOp.output t p bs.length m))
    (bytes : SourceOp.Borrow domain (SourceOp.output t p bs.length m) p bs)
    (clear : SourceOp.MeterClear (t 10) p bs.length) :
    let a := SourceOp.output t p bs.length m
    Span domain v a offset p bs ∧
      (∀ k, k < base v+offset ∨ base v+offset+16 ≤ k → a k = m k) ∧
      ∃ n w, Active domain v w pc a ∧ Link.AtPC text domain s n (start+6) w a := by
  intro a
  obtain ⟨_, w, kept, one, hit⟩ := back
  have test := site.status w
  rw [one, if_neg (by decide)] at test
  have same (k : Nat) (away : k < base v+offset ∨ base v+offset+16 ≤ k) : a k = m k :=
    SourceOp.output.keep (by rw [call.out]; exact away)
  have := bytes.room
  have fields := SourceOp.output.fields (v := t) (m := m)
    (show p < 2^64 by omega) (show bs.length < 2^64 by omega)
  rw [call.out] at fields
  rw [call.machine] at clear
  exact ⟨⟨fields.1, fields.2, bytes, clear⟩, same, _, _,
    call.active.keep kept (fun i lo hi => same i (by omega)), hit.then_tail image (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
