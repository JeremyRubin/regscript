import RegScript.Zstd.LiteralSource
import Zstd.Huffman.EmitAdvancePartState

/-! The descriptor holds the current quota and the common segment size.
    Only the first quota can be partly spent. The fourth may start at
    zero, in which case setup has already checked its residual bits. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

def quota : List Segment → Nat
  | [] => 0
  | x::_ => x.available

def Fresh (width : Nat) : List Nat → Prop
  | [] => True
  | n::ns => n = min width (n+ns.sum) ∧ Fresh width ns

structure Slot (domain : Nat → Prop) (m : RAM) (ptr lo hi idx base : Nat)
    (input : ByteArray) (left : Nat) : Prop where
  valid : idx < 4
  addr : readLE m 8 (ptr+16 * idx+16) = base
  value : readLE m 4 (ptr+16 * idx+24) = left
  start : lo ≤ base
  stop : base + input.size ≤ hi
  bytes : Mapped domain input.size base
  data : ∀ i < input.size, (m (base + i)).toNat = Zstd.byteAt input i
  bound : left ≤ 8 * input.size
  small : left < 2^30

def Slots (domain : Nat → Prop) (m : RAM) (ptr lo hi idx : Nat)
    (tree : Zstd.Huffman) (ss : List Segment) : Prop :=
  ∀ i x, ss[i]? = some x → ∃ base input left,
    Slot domain m ptr lo hi (idx + i) base input left ∧
    x = stream tree input left x.available ∧ (x.available = 0 → left = 0)

structure Queue (domain : Nat → Prop) (m : RAM) (ptr frame work lo hi : Nat)
    (tree : Zstd.Huffman) (idx width : Nat) (ss : List Segment) : Prop where
  desc : Descriptor domain ptr
  codes : CodeTable domain m frame work (Zstd.prepareTable tree.runs) tree.log
  stack : ptr+92 ≤ frame
  buffer : ptr+92 ≤ lo
  workspace : ptr+92 ≤ work
  top : hi < 2^64
  kind : readLE m 4 (ptr+8) = 2 ∨ readLE m 4 (ptr+8) = 3
  count : readLE m 4 (ptr+12) = remaining ss
  index : readLE m 4 (ptr+80) = idx
  size : readLE m 4 (ptr+84) = width
  avail : readLE m 4 (ptr+88) = quota ss
  bound : remaining ss < 2^31
  small : width < 2^31
  positive : 0 < width
  live : 0 < remaining ss → 0 < quota ss
  fresh : Fresh width (ss.tail.map Segment.available)
  slots : Slots domain m ptr lo hi idx tree ss

theorem remaining_cons (x : Segment) (xs : List Segment) :
    remaining (x :: xs) = x.available + remaining xs := rfl

theorem quota_le (ss : List Segment) : quota ss ≤ remaining ss := by
  cases ss <;> simp [quota,remaining]

theorem Fresh.first (h : Fresh width (ss.map Segment.available)) :
    quota ss = min width (remaining ss) := by
  cases ss with
  | nil => simp [quota,remaining]
  | cons x xs =>
    rw [List.map_cons,Fresh] at h
    exact h.1

theorem Slots.head (slots : Slots domain m ptr lo hi idx tree (seg :: ss)) :
    ∃ base input left, Slot domain m ptr lo hi idx base input left ∧
      seg = stream tree input left seg.available ∧ (seg.available = 0 → left = 0) :=
  slots 0 seg rfl

theorem Slots.tail (slots : Slots domain m ptr lo hi idx tree (seg :: ss)) :
    Slots domain m ptr lo hi (idx+1) tree ss := by
  intro i x get
  rw [show idx+1 + i = idx+(i+1) by omega]
  exact slots (i+1) x get

theorem Slots.cons (slot : Slot domain m ptr lo hi idx base input left)
    (eq : seg = stream tree input left seg.available) (empty : seg.available = 0 → left = 0)
    (slots : Slots domain m ptr lo hi (idx+1) tree ss) :
    Slots domain m ptr lo hi idx tree (seg :: ss) := by
  intro i x get
  cases i with
  | zero =>
    have : seg = x := Option.some.inj get
    subst x
    exact ⟨base,input,left,slot,eq,empty⟩
  | succ i =>
    rw [show idx+(i+1) = idx+1 + i by omega]
    exact slots i x get

theorem Queue.same (q : Queue domain m ptr frame work lo hi tree idx width ss)
    (desc : ∀ i, ptr+8 ≤ i → i < ptr+92 → a i = m i)
    (header : ∀ i, frame ≤ i → i < frame+12 → a i = m i)
    (rows : ∀ i, work+5120 ≤ i → i < work+9216 → a i = m i)
    (bytes : ∀ i, lo ≤ i → i < hi → a i = m i) :
    Queue domain a ptr frame work lo hi tree idx width ss := by
  have keep (k : Nat) (h : 8 ≤ k) (e : k+4 ≤ 92) :
      readLE a 4 (ptr+k) = readLE m 4 (ptr+k) :=
    read_same _ _ fun i l r => desc i (by omega) (by omega)
  refine { q with
    codes := q.codes.same header rows
    kind := by rw [keep 8 (by decide) (by decide)]; exact q.kind
    count := (keep 12 (by decide) (by decide)).trans q.count
    index := (keep 80 (by decide) (by decide)).trans q.index
    size := (keep 84 (by decide) (by decide)).trans q.size
    avail := (keep 88 (by decide) (by decide)).trans q.avail
    slots := ?_ }
  intro i x get
  obtain ⟨p,b,k,slot,eq,empty⟩ := q.slots i x get
  have := slot.valid
  have := slot.start
  have := slot.stop
  refine ⟨p,b,k,{ slot with addr := ?_, value := ?_, data := ?_ },eq,empty⟩
  · exact (read_same _ _ fun j l r => desc j (by omega) (by omega)).trans slot.addr
  · exact (read_same _ _ fun j l r => desc j (by omega) (by omega)).trans slot.value
  exact fun j h => by rw [bytes _ (by omega) (by omega),slot.data _ h]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
