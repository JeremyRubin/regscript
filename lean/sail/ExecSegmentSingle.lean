import ExecSegmentSingleCode
import ExecSegmentAppend
import SourceReturn

/-! Call rs_source with the next descriptor. The machine and the
  address of the count survive the lookup in their saved slots. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

variable {i n source loop : Nat} {route : Route} {sel : UInt8}

structure SingleCall (route : Route) (domain : Nat → Prop) (v t : Registers)
    (pc loop start i n : Nat) (sel : UInt8) (m : RAM) : Prop where
  live : Nested route domain v t pc (loop+38) m i n
  abi : SourceOp.Args t (start+72) sel
  machine : t 10 = v 10
  dest : t 12 = v 12+16*n
  cursor : t 8 = route.form.base v+route.form.delta

theorem SingleCode.enter (code : SingleCode (loadLinked text 0) start source)
    (app : AppendCode (loadLinked text 0) start)
    (select : SelectCode (loadLinked text 0) loop start route)
    (layout : Layout (loadLinked text 0) loop route.form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+62) w m)
    (live : Nested route domain v w pc (loop+38) m i n) (tag : w 11 = sel.toNat)
    (machine : w 10 = v 10) (parts : w 12 = v 12) (ptr : w 13 = route.form.base v+route.form.delta)
    (small : n ≤ 64) (room : v 10+352 ≤ 2^64) (area : v 12+1024 ≤ 2^64) :
    if n < 64 then
      ∃ t k, SingleCall route domain v t pc loop start i n sel m ∧
        Link.AtPC text domain s k source t m
    else PolicyOp.Answer text domain s v pc m false := by
  let r := put (put w 14 n) 15 (rv.plus 0 64)
  have held : Nested route domain v r pc (loop+38) m i n :=
    (live.changeReg 14 _ (by decide)).changeReg 15 _ (by decide)
  have := live.stack.room
  have := live.stack.top route.form
  have := route.form.bounds
  have := live.stack.fits 2
  have full : Link.AtPC text domain s (fuel+3) (if n < 64 then start+67 else start+65) r m := by
    apply hit.then_segment image (by decide)
    rw [code.full, ptr, show rv.plus (route.form.base v+route.form.delta) 0 = route.form.base v+route.form.delta from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => live.stack.mapped j (by omega) (by omega)) live.total ?_
    dsimp only
    rw [show put (put w 14 n) 15 (rv.plus 0 64) 15 = 64 from rfl]
    split <;> split <;> first | omega | exact .tail _ _ _ _
  split
  · rename_i ok
    rw [if_pos ok] at full
    have next := full.then_tail image (by decide) (code.args rv r)
    have call := next.then_tail image (by decide) (RV64.Replay.direct_call code.call _)
    let t := put (sourceArgs rv r) 1 (address (start+72))
    have out : t 12 = v 12+16*n := by
      have shift : rv.left n 4 = 16*n :=
        (show ∀ j : Fin 64, rv.left j.val 4 = 16*j.val by decide +kernel) ⟨n, ok⟩
      change rv.plus (w 12) (rv.left n 4) = _
      rw [parts, shift]
      exact Nat.mod_eq_of_lt (by omega)
    have saved : Nested route domain v t pc (loop+38) m i n := by
      unfold t sourceArgs
      iterate 4 refine Nested.changeReg ?_ _ _ (by decide)
      exact held
    have fits : address (start+72) < 2^64 := saved.fits call 1
    refine ⟨t, _, ⟨saved, ⟨rfl, fits, tag, ?_, by rw [out]; omega⟩, machine, out, ?_⟩, call⟩
    · change w 10+352 ≤ _
      exact machine.symm ▸ room
    change rv.plus (w 13) 0 = _
    rw [ptr]
    exact Nat.mod_eq_of_lt (by omega)
  rename_i no
  rw [if_neg no] at full
  exact held.abort app select layout image full

def increment (route : Route) (v : Registers) (m : RAM) (n : Nat) := storeLE m 8 (route.form.base v+route.form.delta) (n+1)

theorem SingleCode.resume {ok : Bool}
    (code : SingleCode (loadLinked text 0) start source)
    (app : AppendCode (loadLinked text 0) start)
    (select : SelectCode (loadLinked text 0) loop start route)
    (layout : Layout (loadLinked text 0) loop route.form) (image : Link.Image text)
    (call : SingleCall route domain v t pc loop start i n sel m)
    (answer : SourceOp.Back text domain s t (start+72) ok.toNat a)
    (kept : ∀ k, bottom v ≤ k → k < v 2 → a k = m k) (space : n < 64) :
    if ok then ∃ k w, Live route domain v w pc (increment route v a n) i (n+1) ∧
      Link.AtPC text domain s k (loop+39) w (increment route v a n)
    else PolicyOp.Answer text domain s v pc a false := by
  obtain ⟨fuel, u, regs, bit, hit⟩ := answer
  have live := call.live.keep regs kept
  have test := code.test rv u
  rw [bit] at test
  cases ok
  · rw [if_pos (show false.toNat = 0 from rfl)] at test
    exact live.failure app select layout image (hit.then_tail image (by decide) test) bit
  rw [if_neg (by decide)] at test
  have step := hit.then_tail image (by decide) test
  let w := put (put u 10 n) 10 (n+1)
  have current : Nested route domain v w pc (loop+38) (increment route v a n) i (n+1) := by
    refine live.update ?_ rfl (fun _ _ _ away => store_outside _ _ _ _ _ (by omega))
      (read_store _ _ _ _ (by omega))
    intro j quiet _ _
    have ne : j ≠ 10 := by rintro rfl; contradiction
    simp only [w, put, if_neg ne]
  apply current.success app select image (fuel := fuel+1+3)
  have := live.stack.room
  have := live.stack.top route.form
  have := route.form.bounds
  have := live.stack.fits 2
  apply step.then_segment image (by decide)
  rw [code.advance, regs 8 rfl, call.cursor,
    show rv.plus (route.form.base v+route.form.delta) 0 = route.form.base v+route.form.delta from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun j lo hi => live.stack.mapped j (by omega) (by omega)) live.total ?_
  rw [show rv.plus n 1 = n+1 from Nat.mod_eq_of_lt (by omega)]
  exact .store rfl (.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
