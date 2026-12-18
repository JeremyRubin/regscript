import RegScript.ZstdNativeBlock
import RegScript.ZstdPrefix

/-! The C decoder tracks the cumulative output position, only testing
the final length when a last block arrives. The wire decoder reserves
each block's output from its remaining budget before rendering. -/
namespace RegScript.Zstd.Native

open ZstdBounds (block blockLimit)

theorem decode_source : z16Function! "decode" =
"static _Bool decode(Z16Workspace *work, Input in, Output *out) {
    if (!work || !out->base || !out->size || read_prefix(&in, &out->tape) != out->size)
        return 0;
    Frame frame = {.work = work, .recent = {1, 4, 8}};
    if (!out->tape)
        return compressed_block(&frame, in, out, out->size) && out->pos == out->size;
    unsigned int blocks = 1 + out->size / 1024;
    while (blocks--)
        {
            const uint8_t *p = take(&in, 3);
            if (!p)
                return 0;
            unsigned int header = le16(p) | ((unsigned int)p[2] << 16);
            unsigned int kind = (header >> 1) & 3;
            unsigned int size = header >> 3;
            if (kind == 3 || !size || size > P2_WINDOW)
                return 0;
            const uint8_t *payload = take(&in, kind == 1 ? 1 : size);
            if (!payload)
                return 0;
            unsigned int limit = smaller(P2_WINDOW, out->size - out->pos);
            if (kind == 2) {
                if (!compressed_block(&frame, (Input){payload, size}, out, limit))
                    return 0;
            } else {
                Literals lit = {.plain = payload, .kind = kind, .left = size};
                if (size > limit || !emit_literals(&frame, out, &lit, size))
                    return 0;
            }
            if (header & 1)
                return !in.n && out->pos == out->size;
        }
    return 0;
}" := rfl

def loop (pages : Placement) (w size : Nat) (input : ByteArray) (c : Cursor)
    (out : Bytes) : Nat → Option Result
  | 0 => none
  | fuel + 1 => do
    let (b, made) ← step pages input c out (smaller w (size - out.size))
    if b.last then
      guard (b.next.offset = input.size ∧ made.size = size)
      return ⟨made, [b.trace]⟩
    let rest ← loop pages w size input b.next made fuel
    return ⟨rest.output, b.trace :: rest.trace⟩

/-- A successful native step already establishes every report check.
In particular there is no extra accounting rejection after the copy. -/
private theorem checked (pages : Placement) (w : Nat) (input : ByteArray) (c : Cursor)
    (out : Bytes) (limit : Nat)
    (valid : if pages.isSome then w = 16384 else out.size + limit ≤ w) :
    step pages input c out limit = (do
      let b ← readBlock nativeModel pages.isSome input c limit
      guard (block w out.size limit b.trace).complete
      let made ← render bulkCopy pages b.literals out 0 b.steps
      return (b, made)) := by
  rw [step_eq]
  apply Option.ext
  rintro ⟨b, made⟩
  simp [Option.bind_eq_some_iff, guard]
  constructor
  · rintro ⟨read, copied⟩
    have ok : step pages input c out limit = some (b, made) := by
      rw [step_eq]
      simp [read, copied]
    exact ⟨b, read, (step_complete ok w valid).1, copied, rfl⟩
  · rintro ⟨_, read, _, copied, rfl⟩
    exact ⟨read, copied⟩

private theorem iterate (pages : Placement) (w : Nat) (input : ByteArray) (c : Cursor)
    (out : Bytes) (left fuel : Nat)
    (valid : if pages.isSome then w = 16384 else out.size + min w left ≤ w) :
    runBlocks nativeModel pages w input c out left (fuel+1) = (do
      let (b, made) ← step pages input c out (min w left)
      let n := (block w out.size (min w left) b.trace).written
      if b.last then
        guard (b.next.offset = input.size ∧ n = left)
        return ⟨made, [b.trace]⟩
      let rest ← runBlocks nativeModel pages w input b.next made (left-n) fuel
      return ⟨rest.output, b.trace :: rest.trace⟩) := by
  rw [checked _ w _ _ _ _ valid, runBlocks]
  simp only [bind, Option.bind_assoc, pure, Option.bind_some]
  rfl

theorem loop_eq (pages : Placement) (w size : Nat) (input : ByteArray) (c : Cursor)
    (out : Bytes) (fuel : Nat) (mode : if pages.isSome then w = 16384 else w = size)
    (fits : out.size ≤ size) :
    loop pages w size input c out fuel =
      runBlocks nativeModel pages w input c out (size - out.size) fuel := by
  induction fuel generalizing out c with
  | zero => rfl
  | succ fuel ih =>
    let limit := min w (size - out.size)
    have valid : if pages.isSome then w = 16384 else out.size + limit ≤ w := by
      unfold limit
      split <;> split at mode <;> first | contradiction | omega
    rw [iterate _ _ _ _ _ _ _ valid, loop, smaller_eq]
    apply Option.bind_congr
    rintro ⟨b, made⟩ ok
    have len : made.size = out.size + (block w out.size limit b.trace).written :=
      (step_complete ok w valid).2
    have bound := (ZstdBounds.block_bound w out.size limit b.trace).2.1
    have room : made.size ≤ size := by unfold limit at *; omega
    have last : (block w out.size limit b.trace).written = size - out.size ↔
        made.size = size := by omega
    have advance : size - out.size - (block w out.size limit b.trace).written =
        size - made.size := by omega
    dsimp only
    split
    · unfold limit at last
      simp only [guard, last]
    · rw [ih _ _ room]
      rw [advance]

private def pack (xs : List WordEncoding.Byte) : ByteArray :=
  ⟨(xs.map UInt8.ofBitVec).toArray⟩

/-- At most one iteration with an implicit last block on a null tape.
An explicit schedule keeps the same initial repeat offsets across
the bounded block loop. -/
def body (h : Prefix) : Option Result :=
  let input := pack h.payload
  let init : Cursor := ⟨0, none, ⟨none, ⟨1, 4, 8⟩⟩⟩
  if h.tape.isEmpty then loop none h.size h.size input init #[] 1
  else loop (some (slotAt (pack h.tape))) window h.size input init #[] (1 + h.size / 1024)

theorem body_eq {bytes physical h} (ok : admit bytes physical = some h) :
    body h = payload wire h := by
  have resident := (prefix_bounds ok).2.2.2.2.2.1
  rw [← nativeModel_eq]
  unfold body payload blockLimit
  by_cases small : h.size ≤ 131072
  · rw [if_pos (resident.mpr small), if_pos (resident.mpr small), if_pos small, if_pos small,
      loop_eq _ _ _ _ _ _ _ (by rfl) (by simp)]
    rfl
  · have scheduled := mt resident.mp small
    rw [if_neg scheduled, if_neg scheduled, if_neg small, if_neg small, slotAt_eq,
      loop_eq _ _ _ _ _ _ _ (by rfl) (by simp)]
    rfl

/-- Successful size admission, followed by the native payload loop.
A separate ABI theorem treats caller-supplied sizes and null buffers. -/
def decode (item : ByteArray) (physical : Nat) : Option Result := do
  let 0x04 :: rest := item.data.toList | none
  let h ← admitted (rest.map UInt8.toBitVec) physical
  body h

/-- The native control flow is compared to the wire specification for
all byte strings. Equality includes failures, the output bytes and the
ordered sequence trace, without hypotheses on the entropy streams. -/
theorem decode_eq (item : ByteArray) (physical : Nat) :
    decode item physical = decodeWith wire item physical := by
  unfold decode decodeWith
  split
  · rename_i rest itemEq
    rw [itemEq]
    simp only [admitted_eq, bind]
    exact Option.bind_congr (fun _ ok => body_eq ok)
  · split <;> first | rfl | grind

end RegScript.Zstd.Native
