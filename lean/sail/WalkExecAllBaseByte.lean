import WalkExecAllBase

/-! The scanner ensures the first operand byte is present. READ and DIGITS reach their nonempty branches with this byte on the stack. -/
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

theorem BaseOperands.first (fields : BaseOperands b args rest)
    (first : BaseOp.firstByte (b.toNat / 16)) :
    ∃ x xs, args = x::xs ∧ xs.length = if b.toNat / 16 = 9 then digitsRest x else 0 := by
  cases fields with
  | shared family read =>
    have eq : b.toNat / 16 = 0 := family
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (fixedWidth
      (show Wire.fixed 1 (args ++ rest) = some (.op args rest) by
        simpa [Wire.frame, eq] using read))
    exact ⟨x, [], rfl, by rw [eq]; rfl⟩
  | digits h width =>
    cases args with
    | nil => simp at width
    | cons x xs =>
      refine ⟨x, xs, rfl, ?_⟩
      rw [if_pos h]
      exact Nat.succ.inj width
  | _ => unfold BaseOp.firstByte at first; omega

def afterFirstByte (kind : Nat) := if kind = 0 then 107 else 202

private theorem present {domain : Nat → Prop} {text : List Nat} {byte fuel pc kind : Nat}
    {x : UInt8} {xs : Bytes}
    (code : BaseOp.ByteCode (loadLinked text 0) base byte) (image : Link.Image text)
    (family : BaseOp.firstByte kind) (back : BaseOp.ByteBack domain t r pc m (x::xs))
    (hit : Link.AtPC text domain s fuel (base+BaseOp.offset kind+4) r m) :
    ∃ u cost, BaseOp.ByteCaller domain t u pc m ∧ u 10 = (if kind = 0 then 0 else 1) ∧
      (kind = 0 → u 11 = 1) ∧ Link.AtPC text domain s cost (base+afterFirstByte kind) u m := by
  have ok : r 10 = 1 := back.result
  rcases family with rfl | rfl
  · have test := code.readCheck rv r
    dsimp only at test
    rw [ok] at test
    rw [if_neg (by change ¬(1:Nat) = 0; decide)] at test
    exact ⟨_, _, ⟨(back.put 11 _ (by decide)).put 10 _ (by decide),
      back.machine, back.dest, back.reader⟩, rfl, fun _ => rfl, hit.then_tail image (by decide) test⟩
  · have test := code.digitsCheck r
    rw [if_neg (by omega)] at test
    exact ⟨_, _, back.toByteCaller, ok, by simp, hit.then_tail image (by decide) test⟩

theorem BaseEntry.firstByte {byte : Nat}
    (h : BaseEntry e base k pos b args rest s w t r m work calls)
    (code : BaseReads e.text e.bytes e.addr e.start base byte)
    (family : BaseOp.firstByte (b.toNat / 16)) :
    let kind := b.toNat / 16
    let z := BaseOp.readRAM t (BaseOp.bytePos kind) (pos+1+(args++rest).length) (args++rest) m
    ∃ x xs u cost, args = x::xs ∧ xs.length = (if kind = 9 then digitsRest x else 0) ∧
      BaseOp.ByteCaller e.domain t u (e.start+273) z ∧
      u 10 = (if kind = 0 then 0 else 1) ∧ (kind = 0 → u 11 = 1) ∧
      readLE z 1 (BaseOp.base t+BaseOp.bytePos kind) = x.toNat ∧
      Link.AtPC e.text e.domain s cost (base+afterFirstByte kind) u z := by
  obtain ⟨x, xs, rfl, width⟩ := h.fields.first family
  obtain ⟨_, hit⟩ := h.hit
  have := h.abi.sp
  have := h.abi.reader
  obtain ⟨u, _, back, next⟩ := code.code.first code.leaf family hit h.active
    (by omega) h.header (fun _ => h.wire) h.input
  obtain ⟨v, cost, live, status, ok, done⟩ := present code.code code.leaf.toImage family
    (x := x) (xs := xs++rest) back next
  exact ⟨x, xs, v, cost, rfl, width, live, status, ok, BaseOp.readRAM.value, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
