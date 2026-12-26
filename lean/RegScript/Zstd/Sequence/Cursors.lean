import RegScript.Zstd.Sequence.Resident
import RegScript.ZstdLiterals

/-! Interleave literal requests with sequence execution. Each request
    decodes into a fresh buffer, so the match history includes exactly
    the literals preceding that match. -/
namespace RegScript.Zstd.Sequence

open LiteralSource

def cursorLoop (window : Nat) (input : ByteArray) (tables : Tables) (states : States)
    (left : Nat) (ss : List Segment) (out : Bytes) (room : Nat) (recent : Recent) :
    Nat → Option Bytes
  | 0 => do
    guard (left = 0 ∧ out.size + remaining ss = window)
    let final ← drain .empty ss
    return out ++ final.data
  | k+1 => do
    let cmd ← seqStep seqOps bitRead input tables states left (remaining ss) room recent k
    let (bytes,rest) ← copy .empty cmd.step.literals ss
    let made ← wireCopy none (out ++ bytes.data) cmd.step.distance cmd.step.length
    cursorLoop window input tables cmd.states cmd.left rest made
      (room-cmd.step.length) cmd.recent k

private theorem scalar_before (lookup : Nat → Option Code) (log : Nat) (input : ByteArray)
    (left : Nat) (before buf : ByteArray) (n : Nat) :
    scalar lookup log input left (before ++ buf) n =
      (scalar lookup log input left buf n).map (fun (k,b) => (k,before ++ b)) := by
  induction n generalizing left buf with
  | zero => rfl
  | succ n ih =>
    rw [scalar,scalar]
    simp only [bind,Option.map_bind,Function.comp_def]
    apply Option.bind_congr
    intro c _
    have push : (before ++ buf).push c.symbol = before ++ buf.push c.symbol := by
      apply ByteArray.ext
      simp
    rw [push,ih]
    split <;> rfl

private theorem read_before (s : Source) (before buf : ByteArray) (n : Nat) :
    LiteralSource.read s (before ++ buf) n =
      (LiteralSource.read s buf n).map (fun (cursor,b) => (cursor,before ++ b)) := by
  cases s with
  | plain => simp [LiteralSource.read,ByteArray.append_assoc]
  | repeated => simp [LiteralSource.read,ByteArray.append_assoc]
  | coded lookup log input left =>
    by_cases small : log ≤ 11
    · simp only [LiteralSource.read,guard,if_pos small,bind,pure,Option.bind_some,
        grouped_eq _ _ _ _ _ _ small,scalar_before]
      cases scalar lookup log input left buf n <;> rfl
    simp only [LiteralSource.read,guard,if_neg small,bind]
    rfl

private theorem drain_before (before buf : ByteArray) (ss : List Segment) :
    drain (before ++ buf) ss = (drain buf ss).map (before ++ ·) := by
  induction ss generalizing buf with
  | nil => rfl
  | cons s ss ih =>
    rw [drain,drain,read_before]
    cases LiteralSource.read s.source buf s.available with
    | none => rfl
    | some pair =>
      obtain ⟨cursor,b⟩ := pair
      by_cases ok : finished cursor
      · simp only [Option.map_some,bind,Option.bind_some,guard,if_pos ok,pure,ih]
      simp only [Option.map_some,bind,Option.bind_some,guard,if_neg ok]
      rfl

private theorem copy_before (before buf : ByteArray) (n : Nat) (ss : List Segment) :
    copy (before ++ buf) n ss = (copy buf n ss).map (fun (b,q) => (before ++ b,q)) := by
  induction ss generalizing buf n with
  | nil => rw [copy,copy]; split <;> rfl
  | cons s ss ih =>
    rw [copy,copy,read_before]
    cases LiteralSource.read s.source buf (min n s.available) with
    | none => rfl
    | some pair =>
      obtain ⟨cursor,b⟩ := pair
      simp only [Option.map_some,bind,Option.bind_some]
      split
      · rfl
      by_cases done : finished cursor
      · simp [guard,done,ih]
      simp [guard,done,failure]

/-- The decoder's destination prefix does not affect literal reads,
    including failed requests and the residual stream cursors. -/
theorem copy_from_empty (old : ByteArray) (n : Nat) (ss : List Segment) :
    copy old n ss = (copy .empty n ss).map (fun (b,q) => (old ++ b,q)) := by
  simpa using copy_before old .empty n ss

theorem drain_request (ss : List Segment) (n : Nat) (fits : n ≤ remaining ss) :
    drain .empty ss = (copy .empty n ss).bind fun (b,q) => (drain .empty q).map (b ++ ·) := by
  rw [← copy_drain .empty n ss fits]
  cases copy .empty n ss with
  | none => rfl
  | some pair =>
    obtain ⟨b,q⟩ := pair
    simpa only [bind,Option.bind_some,ByteArray.append_empty] using drain_before b .empty q

variable {ss rest : List Segment} {buf part : ByteArray} {n : Nat}

private theorem drain_copy (copied : copy .empty n ss = some (part,rest)) :
    drain .empty ss = (drain .empty rest).map (part ++ ·) := by
  have := copy_remaining copied
  rw [drain_request ss n (by omega),copied]
  rfl

private theorem read_backed {s : Segment} {cursor : Source} (valid : backed s)
    (fits : n ≤ s.available) (ok : LiteralSource.read s.source buf n = some (cursor,part)) :
    backed ⟨cursor,s.available-n⟩ := by
  intro input offset plain
  change cursor = .plain input offset at plain
  subst cursor
  cases src : s.source with
  | plain bytes start =>
    have bound := valid bytes start src
    simp [src,LiteralSource.read] at ok
    obtain ⟨⟨rfl,rfl⟩,_⟩ := ok
    dsimp only
    omega
  | repeated => simp [src,LiteralSource.read] at ok
  | coded => simp [src,LiteralSource.read,guard,Option.bind_eq_some_iff] at ok

private theorem copy_backed (valid : ∀ s ∈ ss, backed s)
    (ok : copy buf n ss = some (part,rest)) : ∀ s ∈ rest, backed s := by
  induction ss generalizing buf n rest with
  | nil =>
    simp [copy] at ok
    obtain ⟨_,_,rfl⟩ := ok
    simp
  | cons s ss ih =>
    simp at valid
    simp only [copy,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨cursor,b⟩,step,tail⟩ := ok
    split at tail
    · simp at tail
      rw [← tail.2]
      exact List.forall_mem_cons.mpr ⟨read_backed valid.1 (Nat.min_le_right ..) step,valid.2⟩
    simp [guard,Option.bind_eq_some_iff] at tail
    exact ih valid.2 tail.2

/-- A successful drain can be split exactly at a sequence's literal
    request, even if the request crosses a stream boundary. -/
theorem cursor_split (valid : ∀ s ∈ ss, backed s) (fits : n ≤ remaining ss)
    (full : drain .empty ss = some buf) :
    ∃ bytes rest tail, copy .empty n ss = some (bytes,rest) ∧ bytes.size = n ∧
      (∀ s ∈ rest, backed s) ∧ drain .empty rest = some tail ∧ buf = bytes ++ tail := by
  have split := (copy_drain .empty n ss fits).trans full
  simp only [bind,Option.bind_eq_some_iff] at split
  obtain ⟨⟨bytes,rest⟩,copied,_⟩ := split
  have after := copy_backed valid copied
  have eq := (drain_copy copied).symm.trans full
  cases done : drain .empty rest with
  | none => rw [done] at eq; contradiction
  | some tail =>
    rw [done,Option.map_some] at eq
    have appended := Option.some.inj eq
    refine ⟨bytes,rest,tail,copied,?_,after,done,appended.symm⟩
    have whole := drain_size valid full
    have suffix := drain_size after done
    rw [← appended,ByteArray.size_append] at whole
    have := copy_remaining copied
    omega

variable {input : ByteArray} {tables : Tables} {states : States} {recent : Recent}
  {window left room count : Nat} {out : Bytes}

/-- A bad stream end cannot be hidden behind a sequence or a match.
    This also covers malformed sequence tables and states. -/
theorem cursorLoop_reject (bad : drain .empty ss = none) :
    cursorLoop window input tables states left ss out room recent count = none := by
  induction count generalizing ss states left out room recent with
  | zero =>
    rw [cursorLoop,bad]
    by_cases ok : left = 0 ∧ out.size + remaining ss = window <;>
      simp [guard,ok] <;> rfl
  | succ k ih =>
    rw [cursorLoop]
    cases seqStep seqOps bitRead input tables states left (remaining ss) room recent k with
    | none => rfl
    | some cmd =>
      simp only [bind,Option.bind_some]
      cases copied : copy .empty cmd.step.literals ss with
      | none => rfl
      | some pair =>
        obtain ⟨bytes,rest⟩ := pair
        rw [drain_copy copied] at bad
        have fail : drain .empty rest = none := by simpa using bad
        simp only [Option.bind_some]
        cases wireCopy none (out ++ bytes.data) cmd.step.distance cmd.step.length with
        | none => rfl
        | some made => exact ih fail

private theorem cursorLoop_full (valid : tables.Valid) (indices : states.InRange tables)
    (plan : ∀ s ∈ ss, backed s) (full : drain .empty ss = some buf) (before : Bytes) :
    cursorLoop window input tables states left ss out room recent count =
      residentLoop window input tables states left (before ++ buf.data) before.size out
        room recent count := by
  induction count generalizing states left ss buf before out room recent with
  | zero =>
    have size := drain_size plan full
    simp only [ByteArray.size_empty,Nat.zero_add] at size
    rw [cursorLoop,residentLoop,full,Array.size_append,Nat.add_sub_cancel_left,
      Array.extract_append_right,show buf.data.extract 0 buf.data.size = buf.data by simp,
      ByteArray.size_data (a := buf),size]
    simp only [bind,Option.bind_some]
  | succ k ih =>
    have size := drain_size plan full
    simp only [ByteArray.size_empty,Nat.zero_add] at size
    rw [cursorLoop,residentLoop,Array.size_append,Nat.add_sub_cancel_left,
      ByteArray.size_data (a := buf),size]
    simp only [bind]
    apply Option.bind_congr
    intro cmd read
    have it := iteration valid indices read
    obtain ⟨bytes,rest,tail,copied,width,backing,done,appended⟩ :=
      cursor_split plan it.literals full
    have exactSize : bytes.data.size = cmd.step.literals := width
    have slice : (before ++ buf.data).extract before.size (before.size+cmd.step.literals) =
        bytes.data := by
      rw [Array.extract_append_right,appended,ByteArray.data_append,← exactSize,
        Array.extract_append_left]
      simp
    rw [copied,Option.bind_some,slice]
    apply Option.bind_congr
    intro made _
    rw [ih it.states backing done (before ++ bytes.data),appended,ByteArray.data_append,
      Array.append_assoc,Array.size_append,exactSize]

/-- Eager and interleaved decoding agree on rejection as well as on
    the complete output. The literal cursor plan may be partially used. -/
theorem cursorLoop_backed (valid : tables.Valid) (indices : states.InRange tables)
    (plan : ∀ s ∈ ss, backed s) :
    cursorLoop window input tables states left ss out room recent count = (do
      let lit ← drain .empty ss
      residentLoop window input tables states left lit.data 0 out room recent count) := by
  cases full : drain .empty ss with
  | none => exact cursorLoop_reject full
  | some lit =>
    simpa only [Array.empty_append,Array.size_empty,bind,Option.bind_some] using
      (cursorLoop_full (window := window) (input := input) (left := left) (out := out)
        (room := room) (recent := recent) (count := count) valid indices plan full #[])

theorem cursorLoop_eq {tree : Huffman} {payload : ByteArray} {four : Bool}
    (valid : tables.Valid) (indices : states.InRange tables)
    (plan : streams tree payload n four = some ss) :
    cursorLoop window input tables states left ss out room recent count = (do
      let lit ← drain .empty ss
      residentLoop window input tables states left lit.data 0 out room recent count) :=
  cursorLoop_backed valid indices (streams_backed plan)

end RegScript.Zstd.Sequence
