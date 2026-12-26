import WalkHelper

/-! Linked layout for the packed VERIFY_EQUAL reader. The optimized
  scan helper always passes a null literal output to rs_take. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Equality

def layout : Helper :=
  ⟨32, 8, [(1,24), (8,16), (9,8)], by decide, by decide, by decide,
    by decide, by decide, by decide⟩

def args (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 56)) 10 (op.plus (w 12) 0)

def first (op : Alu) (w : Registers) :=
  put (put w 9 (op.plus (w 11) 0)) 8 (op.plus (w 10) 0)

def length (op : Alu) (w : Registers) :=
  let tag := op.mask (w 10) 255
  put (put (put w 10 tag) 11 (op.mask tag 127)) 12 (op.plus 0 255)

def extended (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 7)) 10 (op.plus (w 8) 0)

def skip (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 8) 0)) 12 (op.plus 0 0)

structure Code (code : List Insn) (start site byte take : Nat) : Prop where
  args : ∀ op w, runSegment code op 4 (start+403) w =
    runSegment code op 2 (start+405) (Equality.args op w)
  call : Replay.callTarget code (start+405) = some (address site)
  back : ∀ w, runSegment code rv 1 (start+407) w = .tail (address (start+437)) w
  push : layout.prologue code site
  first : ∀ op w, runSegment code op 4 (site+4) w =
    runSegment code op 2 (site+6) (Equality.first op w)
  tag : Replay.callTarget code (site+6) = some (address byte)
  test : ∀ w, runSegment code rv 1 (site+8) w =
    if w 10 = 0 then .tail (address (site+32)) w else .tail (address (site+9)) w
  sign : ∀ op w, runSegment code op 2 (site+9) w =
    .read 1 (op.plus (w 9) 0) fun n =>
      let t := put w 10 (op.signed 8 n)
      if op.signedKey (op.signed 8 n) < op.signedKey 0 then .tail (address (site+13)) t
      else .tail (address (site+11)) t
  scalar : ∀ op w, runSegment code op 2 (site+11) w =
    .tail (address (site+32)) (put w 10 (op.plus 0 1))
  length : ∀ op w, runSegment code op 5 (site+13) w =
    let t := Equality.length op w
    .write 1 (op.plus (w 2) 7) (op.byte (t 11))
      (if t 10 ≠ t 12 then .tail (address (site+28)) t else .tail (address (site+18)) t)
  extended : ∀ op w, runSegment code op 4 (site+18) w =
    runSegment code op 2 (site+20) (Equality.extended op w)
  size : Replay.callTarget code (site+20) = some (address byte)
  valid : ∀ op w, runSegment code op 3 (site+22) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (site+32)) t else .tail (address (site+25)) t
  minimal : ∀ op w, runSegment code op 3 (site+25) w =
    .read 1 (op.plus (w 2) 7) fun n =>
      let t := put (put w 11 n) 12 (op.plus 0 127)
      if n < op.plus 0 127 then .tail (address (site+32)) t else .tail (address (site+28)) t
  skip : ∀ op w, runSegment code op 4 (site+28) w =
    runSegment code op 2 (site+30) (Equality.skip op w)
  span : Replay.callTarget code (site+30) = some (address take)
  pop : Link.Epilogue code (site+32) layout.size layout.regs

structure Reader (text : List Nat) (start site byte take : Nat) : Prop where
  code : Code (loadLinked text 0) start site byte take
  leaf : Link.Leaf text byte rsByteBytes
  take : Link.Leaf text take rsTakeBytes
  exit_ : ScanExit text start

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte take fuel k : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs pre : List UInt8} {result : Option Wire.Frame}

theorem Reader.finish (r : Reader text start site byte take) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+32) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+407))
    (out : ScanResult v p len a (w 10) result) :
    OperandStep text domain s v pc p len m result := by
  obtain ⟨_, t, _, frame, eq, next⟩ := n.finish h r.leaf.toImage r.code.pop hit link
  have status := r.exit_.packed (next.then_tail r.leaf.toImage (by decide) (r.code.back t)) frame
  rw [eq] at status
  exact out.step n.same (fun _ => status)

def literal (pre : List UInt8) (k : Nat) (bs : List UInt8) :=
  if k ≤ bs.length then some (Wire.Frame.op (pre ++ bs.take k) (bs.drop k)) else none

theorem Reader.span (r : Reader text start site byte take) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+28) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+407))
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12) (size : w 11 = k) :
    OperandStep text domain s v pc p len m (literal pre k bs) := by
  have setup := r.code.skip rv w
  rw [Replay.direct_call r.code.span] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (skip rv w) 1 (address (site+32))) a := by
    unfold skip
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have ptr : rv.plus (w 8) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  obtain ⟨_, abi, after⟩ := operand_skip r.take call (pc := site+32) rfl ptr size rfl h.header input
  unfold literal
  by_cases ok : k ≤ bs.length
  · rw [if_pos ok] at after ⊢
    exact r.finish h after.2.1 ((args.resume abi).advance h) link ⟨after.1, after.2.2⟩
  rw [if_neg ok] at after ⊢
  exact r.finish h after.2 (args.resume abi) link after.1

end Equality

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
