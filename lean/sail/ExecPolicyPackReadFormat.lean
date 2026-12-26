import ExecPolicyPackReadCode

/-! The reader updates only the one-byte format and the program
  cursor. Both are disjoint from the previously acquired span. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Pair CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m a : RAM}
  {text : List Nat} {pc policy fuel operand byte source len p i : Nat}
  {kind sel format : UInt8} {bs xs : Bytes} {work : Work} {x : Option Bytes}

def offset (kind : UInt8) := if kind = 44 then 245 else if kind = 45 then 551 else 752

def formatRAM (v : Registers) (len : Nat) (f : UInt8) (bs : Bytes) (m : RAM) :=
  storeLE (OperandReader.advance (v 11) len (f::bs) 1 m) 1 (base v+543) f.toNat

private theorem ReadCode.fetch (code : ReadCode (loadLinked text 0) policy operand byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (policy+539) w m) (active : Active domain v w pc m)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (format::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    let z := formatRAM v len format bs m
    ∃ u, Active domain v u pc z ∧ u 10 = 0 ∧ OperandReader (v 11) p len z bs ∧
      readLE z 1 (base v+543) = format.toNat ∧
      Link.AtPC text domain s (fuel+4+12+3) (policy+546) u z := by
  have linked := code.setup rv w
  rw [Replay.direct_call code.read] at linked
  let r := put (byteArgs rv w) 1 (address (policy+543))
  have start : Link.AtPC text domain s (fuel+4) byte r m :=
    hit.then_tail leaf.toImage (by decide) linked
  have := active.stack.top
  have := active.stack.fits 2
  have rd : r 10 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dst : r 11 = base v+543 := by
    change rv.plus (w 2) 543 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, keep, ok, done, tail, stored⟩ := operand_byte leaf start (pc := policy+543)
    rfl rd dst header wire input (by omega) (by omega) (by omega)
  have check := code.valid rv u
  rw [ok] at check
  let t := put (put u 11 1) 10 0
  change (runSegment _ _ _ _ _) = (if (1:Nat) = 0 then _ else _) at check
  rw [if_neg (by decide)] at check
  have entered : Active domain v r pc m := by
    refine ⟨?_, active.machine, active.dest, active.kind, active.reader⟩
    unfold r byteArgs
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have preserved : Preserved r t :=
    (keep.trans (.put_reg _ _ _ rfl)).trans (.put_reg _ _ _ rfl)
  refine ⟨t, entered.keep preserved ?_, rfl, tail, stored,
    done.then_tail leaf.toImage (by decide) check⟩
  intro k lo hi
  unfold formatRAM OperandReader.advance
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

private theorem ReadCode.check (code : ReadCode (loadLinked text 0) policy operand byte)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+546) w m) (active : Active domain v w pc m)
    (zero : w 10 = 0) (op : v 12 = kind.toNat) (other : kind ≠ 44)
    (stored : readLE m 1 (base v+543) = format.toNat) :
    if 2 < format.toNat then Answer text domain s v pc m false
    else ∃ n u, Active domain v u pc m ∧ u 12 = format.toNat ∧
      Link.AtPC text domain s n (policy+offset kind) u m := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := put (put w 12 format.toNat) 11 2
  have step : Link.AtPC text domain s (fuel+3)
      (if 2 < format.toNat then policy+855 else policy+549) t m := by
    apply hit.then_segment image (by decide)
    rw [code.format, active.sp,
      show rv.plus (base v) 543 = base v+543 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) stored ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  have kept : Preserved w t := (Preserved.put_reg w 12 format.toNat rfl).trans (.put_reg _ 11 2 rfl)
  have frame := active.keep kept (fun _ _ _ => rfl)
  split
  · rename_i invalid
    rw [if_pos invalid] at step
    exact frame.toFrame.answer layout image step zero
  rename_i valid
  rw [if_neg valid] at step
  have next := code.unpack t
  rw [frame.kind, op] at next
  refine ⟨fuel+3+2, put t 10 45, frame.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl), rfl, ?_⟩
  unfold offset
  rw [if_neg other]
  split
  · rename_i eq
    rw [if_neg (show ¬kind.toNat ≠ 45 by subst kind; decide)] at next
    exact step.then_tail image (by decide) next
  rename_i ne
  rw [if_pos (show kind.toNat ≠ 45 from fun h => ne (UInt8.toNat_inj.mp h))] at next
  exact step.then_tail image (by decide) next

theorem ReadCode.withFormat (code : ReadCode (loadLinked text 0) policy operand byte)
    (layout : Layout (loadLinked text 0) policy) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (policy+539) w a) (active : Active domain v w pc a)
    (op : v 12 = kind.toNat) (other : kind ≠ 44)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len a (format::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (writes : Scratch v a m) (span : Span domain v a 16 i xs) (kept : Retained v i xs) :
    let z := formatRAM v len format bs a
    Scratch v z m ∧
      if 2 < format.toNat then Answer text domain s v pc z false
      else ∃ n u, Active domain v u pc z ∧ OperandReader (v 11) p len z bs ∧
        Span domain v z 16 i xs ∧ u 12 = format.toNat ∧
        readLE z 1 (base v+543) = format.toNat ∧
        Link.AtPC text domain s n (policy+offset kind) u z := by
  intro z
  have top := active.stack.top
  obtain ⟨u, live, zero, tail, stored, next⟩ :=
    code.fetch leaf hit active header above wire input apart
  have same (k : Nat) (away : k < base v+543 ∨ base v+543+16 ≤ k)
      (cursor : k < v 11+16 ∨ v 11+24 ≤ k) : z k = a k := by
    unfold z formatRAM OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]
  refine ⟨fun k area pos => (same k (by omega) pos).trans (writes k area pos), ?_⟩
  have branch := code.check layout leaf.toImage next live zero op other stored
  split
  · rwa [if_pos (by assumption)] at branch
  rw [if_neg (by assumption)] at branch
  obtain ⟨n, t, frame, value, endPC⟩ := branch
  exact ⟨n, t, frame, tail, span.second (other := 543) kept (by decide) (by decide) (by decide)
    top above same, value, stored, endPC⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
