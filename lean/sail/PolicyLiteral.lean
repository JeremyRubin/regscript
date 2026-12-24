import PolicyCompact
import RegScript.FrameGeometry

/-! Policy literals use a CompactSize length followed by an exact span. -/
namespace RegScript.RV64.SailProof.Policy

open Verifier Base CSource.ReleaseFrame

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def saveArgs (op : Alu) (w : Registers) (offset : Nat) :=
  put (put w 11 (op.plus (w 2) offset)) 8 (op.plus (w 10) 0)

def measured (op : Alu) (w : Registers) (len pos n : Nat) :=
  let t := put (put (put w 12 len) 13 pos) 11 n
  put t 12 (op.minus len pos)

structure Literal (text : List Nat) (start compact : Nat) : Prop where
  read : ReadCompact text start compact 30
  args : ∀ op w, runSegment (loadLinked text 0) op 4 (start+28) w =
    runSegment (loadLinked text 0) op 2 (start+30) (saveArgs op w 8)
  size : ∀ op w, runSegment (loadLinked text 0) op 5 (start+33) w =
    .read 8 (op.plus (w 8) 8) fun len =>
    .read 8 (op.plus (w 8) 16) fun pos =>
    .read 8 (op.plus (w 2) 8) fun k =>
      let t := measured op w len pos k
      if t 12 ≥ k then .tail (address (start+49)) t else .tail (address (start+38)) t
  short : ∀ op w, runSegment (loadLinked text 0) op 1 (start+38) w =
    .tail (address (start+61)) w

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {compact take k s0 : Nat} {rest : List UInt8}

theorem saveArgs.live (h : Active v m w a s0) (r : Resources domain v p len pc)
    (rd : w 10 = v 10) (offset : Nat) : Active v m (saveArgs rv w offset) a :=
  saveReader (h.write 11 _ (by decide)) r rd

private theorem Literal.check (code : Literal text start compact) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+33) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a rest) (out : readLE a 8 (base v+8) = k) :
    Link.AtPC text domain s (fuel+5) (if rest.length ≥ k then start+49 else start+38)
      (measured rv w len (len-rest.length) k) a := by
  have := input.room
  have := input.fits
  have := input.remaining
  apply hit.then_segment image (k := 5) (by decide)
  rw [code.size, h.rd, localSlot h r,
    show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => r.header i (by omega) (by omega)) input.size ?_
  refine Link.Reaches.load (fun i lo hi => r.header i (by omega) (by omega)) input.pos ?_
  refine Link.Reaches.load (fun i lo hi => r.stack i (by omega) (by omega)) out ?_
  have val (op : Alu) : measured op w len (len-rest.length) k 12 =
      op.minus len (len-rest.length) := rfl
  have remaining : rv.minus len (len-rest.length) = rest.length := by
    change (len+2^64-(len-rest.length)) % 2^64 = _
    omega
  dsimp only
  rw [val, remaining]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem Literal.payload (code : Literal text start compact)
    (tail : Skip text start take) (hit : Link.AtPC text domain s fuel (start+33) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a rest) (out : readLE a 8 (base v+8) = k) :
    Done text domain s v pc p len m (Wire.fixed k rest) := by
  have step := code.check tail.image hit h r input out
  have live (op : Alu) : Active v m (measured op w len (len-rest.length) k) a := by
    unfold measured
    iterate 4 refine Active.write ?_ _ _ (by decide)
    exact h
  by_cases fits : rest.length ≥ k
  · rw [if_pos fits] at step
    exact tail.payload step (live rv) r input rfl
  rw [if_neg fits] at step
  rw [Wire.CPolicyFrame.fixed_prefix, if_neg fits]
  exact tail.reject (step.then_tail tail.image (by decide) (code.short rv _)) (live rv) r

theorem Literal.run (code : Literal text start compact) (tail : Skip text start take)
    (hit : Link.AtPC text domain s fuel (start+28) w a)
    (h : Active v m w a s0) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (rd : w 10 = v 10) :
    Done text domain s v pc p len m (Wire.CPolicyFrame.framed 4 kind bs) := by
  have setup := code.args rv w
  rw [Replay.direct_call code.read.call] at setup
  have call := hit.then_tail tail.image (by decide) setup
  have args := (saveArgs.live h r rd 8).write 1 (address (start+32)) (by decide)
  have result := code.read.run tail.toExit call args r input rfl rd (localSlot h r)
  rw [Wire.CPolicyFrame.framed]
  cases parsed : VM.readCompact bs with
  | none =>
    rw [parsed] at result
    exact result
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    rw [parsed] at result
    obtain ⟨_, _, live, suffix, value, back⟩ := result
    obtain ⟨pre, width, eq⟩ := Wire.compact_prefix _ _ _ parsed
    change Done text domain s v pc p len m
      (Wire.fixed (1+Wire.compactWidth n+n) (kind::bs))
    rw [eq, ← width, Nat.add_comm 1]
    exact (code.payload tail back live r suffix value).prefix (pre := kind::pre)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Policy
