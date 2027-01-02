import ExecHashPathInputs
import ExecHashPathHeader
import ExecHashPathAdvance
import ExecHashRoundsCounter
import Link.ServiceCall

/-! Keep the first three descriptors fixed as the tail descriptors
  change. Both the initial prefix and the siblings outlive the loop. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start fuel index width size depth h : Nat}
  {svc : Link.Services} {pre node siblings reply : Bytes} {p q sib table : Nat}

def PathSaved (v : Registers) (a m : RAM) : Prop :=
  ∀ j, (j < base v+56 ∨ base v+104 ≤ j) → (j < base v+128 ∨ base v+144 ≤ j) →
    (j < base v+168 ∨ base v+200 ≤ j) → (j < base v+248 ∨ base v+280 ≤ j) → a j = m j

theorem PathSaved.refl (v : Registers) (m : RAM) : PathSaved v m m := fun _ _ _ _ _ => rfl

theorem PathSaved.trans (last : PathSaved v z a) (first : PathSaved v a m) : PathSaved v z m :=
  fun j x y a b => (last j x y a b).trans (first j x y a b)

structure PathData (domain : Nat → Prop) (svc : Link.Services) (v : Registers) (pc table : Nat)
    (m : RAM) (pre siblings : Bytes) (p sib width size depth : Nat) : Prop where
  stack : Stack domain v pc
  low : 1 ≤ width
  high : width ≤ 8
  positive : 1 ≤ size
  bound : size ≤ 32
  limit : depth ≤ 127
  aligned : base v % 8 = 0
  machine : Mapped domain 352 (v 10)
  fits : v 10+352 ≤ 2^64
  above : v 2 ≤ v 10
  field : readLE m 8 (v 10+8) = table
  slots : Mapped domain 72 table
  room : table+72 ≤ 2^64
  safe : table+72 ≤ base v ∨ v 2 ≤ table
  context : readLE m 8 table = svc.user
  target : readLE m 8 (table+40) = address svc.digestPC
  prePtr : readLE m 8 (base v+200) = p
  preSize : readLE m 8 (base v+208) = pre.length
  levelPtr : readLE m 8 (base v+216) = base v+96
  levelLen : readLE m 8 (base v+224) = width
  indexPtr : readLE m 8 (base v+232) = base v+88
  indexLen : readLE m 8 (base v+240) = width
  prefixBytes : SourceOp.Borrow domain m p pre
  prefixSafe : p+pre.length ≤ base v ∨ v 2 ≤ p
  siblingsPtr : readLE m 8 (base v+112) = sib
  siblingBytes : SourceOp.Borrow domain m sib siblings
  siblingSafe : sib+siblings.length ≤ base v ∨ v 2 ≤ sib ∨ siblings = []
  length : siblings.length = depth*size

structure PathCurrent (domain : Nat → Prop) (v : Registers) (m a : RAM)
    (width size : Nat) (xs : Bytes) : Prop where
  saved : PathSaved v a m
  counter : Rounds.Counter a (base v+96) width
  node : ∃ q, readLE a 8 (base v+128) = q ∧ readLE a 8 (base v+136) = size ∧
    SourceOp.Borrow domain a q xs ∧ (q+xs.length ≤ base v+88 ∨ v 2 ≤ q)
  len : xs.length = size

theorem PathData.request (data : PathData domain svc v pc table m pre siblings p sib width size depth)
    (same : PathSaved v a m) :
    readLE a 8 (v 10+8) = table ∧ readLE a 8 table = svc.user ∧
      readLE a 8 (table+40) = address svc.digestPC := by
  have := data.stack.top
  have := data.safe
  have := data.above
  refine ⟨(read_same _ _ ?_).trans data.field, (read_same _ _ ?_).trans data.context,
    (read_same _ _ ?_).trans data.target⟩
  all_goals exact fun j lo hi => same j (by omega) (by omega) (by omega) (by omega)

theorem PathData.prefix (data : PathData domain svc v pc table m pre siblings p sib width size depth)
    (same : PathSaved v a m)
    (height : SourceOp.Borrow domain a (base v+96) (VM.bigEndian h width))
    (addr : SourceOp.Borrow domain a (base v+88) (VM.bigEndian index width)) :
    PathPrefix domain v a pre width h index := by
  have := data.stack.top
  have := data.prefixSafe
  have := data.high
  have len (i : Nat) : (VM.bigEndian i width).length = width := by simp [VM.bigEndian]
  have kept (i : Nat) (low : 200 ≤ i) (high : i ≤ 240) :
      readLE a 8 (base v + i) = readLE m 8 (base v + i) :=
    read_same _ _ (fun j lo hi => same j (by omega) (by omega) (by omega) (by omega))
  exact ⟨⟨p, (kept 200 (by decide) (by decide)).trans data.prePtr,
      (kept 208 (by decide) (by decide)).trans data.preSize,
      data.prefixBytes.keep (fun j lo hi => same j (by omega) (by omega) (by omega) (by omega)),
      by omega⟩,
    ⟨_, (kept 216 (by decide) (by decide)).trans data.levelPtr,
      (kept 224 (by decide) (by decide)).trans (data.levelLen.trans (len h).symm),
      height, by rw [len]; omega⟩,
    ⟨_, (kept 232 (by decide) (by decide)).trans data.indexPtr,
      (kept 240 (by decide) (by decide)).trans (data.indexLen.trans (len index).symm),
      addr, by rw [len]; omega⟩⟩

theorem PathCurrent.publish
    (data : PathData domain svc v pc table m pre siblings p sib width size depth)
    (saved : PathSaved v a m) (counter : Rounds.Counter a (base v+96) width)
    (len : reply.length = 32)
    (bytes : SourceOp.Borrow domain a (base v+56) (reply.take size)) :
    PathCurrent domain v m (pathPublish v a size) width size (reply.take size) := by
  have := data.bound
  have short : (reply.take size).length = size := by rw [List.length_take]; omega
  obtain ⟨ptr, sz⟩ := pathPublish.words data.stack data.bound a
  exact ⟨fun j x y z w => (pathPublish.keep y).trans (saved j x y z w),
    counter.keep (fun j lo hi => pathPublish.keep (by have := data.high; omega)),
    ⟨_,ptr,sz, bytes.keep (fun j lo hi => pathPublish.keep (by omega)), .inl (by omega)⟩,
    short⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
