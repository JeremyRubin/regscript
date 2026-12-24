import WalkExecAllBase
import Link.Tail

/-! The base HASH, PATH, CHAIN and short SLICE handlers restore their
  caller registers and tail-call the linked handler. SLICE checks the
  pool first and changes the operation argument to the short form. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl
open Verifier CSource.Charge

variable {e : Main} {k : Scope} {base pos cursor : Nat} {b : UInt8} {args rest : Bytes}
  {s : Cpu} {a m z : RAM} {w t r : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {effects : ReleaseControl.Effects State}
  {defs : List Routine} {data : Payload}

variable {domain : Nat → Prop} {text : List Nat} {site pc fuel dest hash slice : Nat}

/-- The non-null pool selects the packed operand grammar. -/
def PoolCheck (code : List Insn) (site fallback : Nat) :=
  ∀ op r, runSegment code op 2 site r =
    .read 8 (op.plus (r 8) 352) fun pool =>
      if pool = 0 then .tail (address fallback) (put r 10 pool)
      else .tail (address (site+2)) (put r 10 pool)

theorem PoolCheck.packed {fallback : Nat}
    (code : PoolCheck (loadLinked text 0) site fallback) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site r m) (active : BaseOp.Active domain t r pc m)
    (pool : BaseOp.Packed domain t m) :
    Link.AtPC text domain s (fuel+2) (site+2) (put r 10 (readLE m 8 (t 10+352))) m := by
  apply hit.then_segment image (by decide)
  have := pool.room
  rw [code rv, active.machine, show rv.plus (t 10) 352 = t 10+352 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load pool.mapped rfl ?_
  rw [if_neg pool.pool]
  exact Link.Reaches.tail _ _ _ _

structure BaseForward (code : List Insn) (site dest : Nat) : Prop where
  setup : ∀ op r, runSegment code op 12 site r =
    let u := put (put (put r 10 (op.plus (r 8) 0)) 11 (op.plus (r 18) 0)) 13 (op.plus (r 9) 0)
    Spill.restore op (r 2) (fun v =>
      .tail (address (site+12)) (put v 2 (op.plus (v 2) 1648))) BaseOp.slots u
  jump : Link.tailTarget code (site+12) = some (address dest)

structure BaseTails (code : List Insn) (base hash slice : Nat) : Prop where
  hashing : BaseForward code (base+21) hash
  packed : PoolCheck code (base+156) (base+305)
  short : ∀ op r, runSegment code op 1 (base+158) r =
    .tail (address (base+159)) (put r 12 (op.plus 0 48))
  slicing : BaseForward code (base+159) slice

private theorem reload {slots : List (Nat × Nat)} {endAt : Link.Exit} {next : Registers → Trace}
    (frame : BaseOp.Frame domain t r pc m) (sub : slots ⊆ BaseOp.slots)
    (done : Link.Reaches domain (next (Spill.reset t slots w)) m endAt) :
    Link.Reaches domain (Spill.restore rv (BaseOp.base t) next slots w) m endAt := by
  induction slots generalizing w with
  | nil => exact done
  | cons x xs ih =>
    have mem := sub List.mem_cons_self
    have := BaseOp.slots.inside x mem
    have := frame.stack.top
    have := frame.stack.fits 2
    rw [Spill.restore, show rv.plus (BaseOp.base t) x.2 = BaseOp.base t+x.2 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega))
      (frame.stored x mem) ?_
    exact ih (fun _ h => sub (List.mem_cons_of_mem _ h)) done

theorem BaseForward.run (code : BaseForward (loadLinked text 0) site dest)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site r m)
    (active : BaseOp.ByteCaller domain t r pc m) :
    ∃ u, Preserved t u ∧ u 10 = t 10 ∧ u 11 = t 11 ∧ u 12 = r 12 ∧ u 13 = t 13 ∧
      Link.AtPC text domain s (fuel+12+2) dest u m := by
  let a := put (put (put r 10 (t 10)) 11 (t 11)) 13 (t 13)
  let restored := Spill.reset t BaseOp.slots a
  have sp : restored 2 = BaseOp.base t := active.sp
  have pop : Link.AtPC text domain s (fuel+12) (site+12) (put restored 2 (t 2)) m := by
    apply hit.then_segment image (by decide)
    rw [code.setup, active.machine, active.reader, active.dest, active.sp,
      show rv.plus (t 10) 0 = t 10 from Nat.mod_eq_of_lt (active.stack.fits 10),
      show rv.plus (t 11) 0 = t 11 from Nat.mod_eq_of_lt (active.stack.fits 11),
      show rv.plus (t 13) 0 = t 13 from Nat.mod_eq_of_lt (active.stack.fits 13)]
    apply reload active.toFrame (List.Subset.refl _)
    have top : restored 2+1648 = t 2 := by rw [sp, active.stack.top]
    have add : rv.plus (restored 2) 1648 = t 2 :=
      (Nat.mod_eq_of_lt (by have := active.stack.fits 2; omega)).trans top
    change Link.Reaches _ (.tail _ (put restored 2 (rv.plus (restored 2) 1648))) _ _
    rw [add]
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨upper, step⟩ := Link.tailJump code.jump
  refine ⟨put (put restored 2 (t 2)) 6 upper, ?_, rfl, rfl, rfl, rfl,
    pop.then_tail image (by decide) (step _)⟩
  intro i quiet
  have ne : i ≠ 6 := by rintro rfl; contradiction
  rw [put, if_neg ne]
  by_cases eq : i = 2
  · subst i; rfl
  rw [put, if_neg eq]
  apply Spill.reset_eq
  by_cases mem : i ∈ BaseOp.slots.map Prod.fst
  · exact .inr mem
  exact .inl ((((active.put 10 (t 10) (by decide)).put 11 (t 11) (by decide)).put
    13 (t 13) (by decide)).fixed i quiet eq mem)

theorem BaseEntry.tail (h : BaseEntry e base k pos b args rest s w t r m work calls)
    (code : BaseTails (loadLinked e.text 0) base hash slice) (image : Link.Image e.text)
    (family : b.toNat/16 = 1 ∨ b.toNat/16 = 7 ∨ b.toNat/16 = 14 ∨ b.toNat/16 = 3) :
    let short := b.toNat/16 = 3
    ∃ u fuel, Preserved t u ∧ u 10 = t 10 ∧ u 11 = t 11 ∧
      u 12 = (if short then 48 else b.toNat/16) ∧ u 13 = t 13 ∧
      Link.AtPC e.text e.domain s fuel (if short then slice else hash) u m := by
  obtain ⟨_, hit⟩ := h.hit
  dsimp only
  by_cases short : b.toNat/16 = 3
  · rw [short] at hit
    have next := code.packed.packed image hit h.active h.packed
    have entry := next.then_tail image (by decide) (code.short rv _)
    obtain ⟨u, save, machine, reader, kind, dst, done⟩ := code.slicing.run image entry
      ⟨(h.active.put 10 _ (by decide)).put 12 _ (by decide),
       h.active.machine, h.active.dest, h.active.reader⟩
    rw [if_pos short, if_pos short]
    exact ⟨u, _, save, machine, reader, kind, dst, done⟩
  have off : BaseOp.offset (b.toNat/16) = 21 := by
    rcases family with h|h|h|h <;> first | rw [h]; rfl | contradiction
  rw [off] at hit
  obtain ⟨u, save, machine, reader, kind, dst, done⟩ := code.hashing.run image hit h.active.byteCaller
  rw [if_neg short, if_neg short]
  exact ⟨u, _, save, machine, reader, kind.trans (h.active.kind.trans h.abi.op), dst, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
