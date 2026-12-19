import RegScript.CSource.Header.Control
import RegScript.CSourcePolicyRead

namespace RegScript.CSource.ScanControl
open Wire

/-- Comparisons and narrowing casts used to delimit the two IF arms. -/
private structure BranchBounds where
  strict : Bool
  bits : Nat

private def BranchBounds.lines (b : BranchBounds) : List String :=
  let cmp := if b.strict then ">" else ">="
  let word := "uint" ++ toString b.bits ++ "_t"
  ["    if (yes_size " ++ cmp ++ " r->bytes.len - r->pos)", "        return 0;",
   "    " ++ word ++ " split = (" ++ word ++ ")(r->pos + yes_size);",
   "    if (no_size " ++ cmp ++ " r->bytes.len - split)", "        return 0;",
   "    " ++ word ++ " resume = (" ++ word ++ ")(split + no_size);"]

private def bounds : {b : BranchBounds //
    ((cFunctionLines! "enter_branch").drop 1).take b.lines.length = b.lines} :=
  ⟨⟨true, 32⟩, by decide +kernel⟩

private def fits (n remaining : Nat) :=
  if bounds.val.strict then decide (n ≤ remaining) else decide (n < remaining)

/-- Match the physical reader result with the decoded byte suffix, including
the cursor that the next operand read sees. -/
def Aligned (mem : Bytes) (max : Nat) (r : Reader) (bs : Bytes) : Prop :=
  r.Live mem max ∧ r.unread mem = bs

theorem compact_aligned {mem bs : Bytes} {max : Nat} {r : Reader}
    (live : Aligned mem max r bs) :
    Option.Rel (fun (a : Nat × Reader) (b : Nat × Bytes) =>
      a.1 = b.1 ∧ a.2.pos = r.pos + compactWidth b.1 ∧ Aligned mem max a.2 b.2)
      (PolicyRead.compact? mem r) (VM.readCompact bs) := by
  obtain ⟨hr, rfl⟩ := live
  rw [PolicyRead.compact_step hr]
  cases h : VM.readCompact (r.unread mem) with
  | none => exact .none
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    cases cells : r.unread mem with
    | nil => rw [cells] at h; cases h
    | cons tag more =>
      have parsed := cells ▸ h
      obtain ⟨width, suffix⟩ := CPolicyFrame.prefix_width tag more tail n parsed
      have fits := PolicyRead.compact_room parsed
      refine .some ⟨rfl, rfl, Reader.skip_live hr ?_, ?_⟩
      · rwa [← Reader.unread_length hr, cells]
      · simp [Reader.unread_skip, cells, width, Nat.add_comm 1, suffix]

private def splitBody (n : Nat) (r : Reader) (mem : Bytes) : Option (Bytes × Bytes) :=
  if HeaderControl.loop.tooLong n (r.len - r.pos) then none
  else some ((r.unread mem).take n, (r.unread mem).drop n)

private theorem split_eq {max : Nat} {mem : Bytes} {r : Reader}
    (h : r.Live mem max) (n : Nat) :
    splitBody n r mem = span n (r.unread mem) := by
  simp only [splitBody,HeaderControl.too_long]
  by_cases fits : n ≤ r.len - r.pos
  · simp [span, Reader.unread_length h, Nat.not_lt_of_ge fits, fits]
  · have short := Nat.lt_of_not_ge fits
    simp [span, Reader.unread_length h, short, Nat.min_eq_right (Nat.le_of_lt short),
      Nat.ne_of_lt short]

/-- Scan-mode REPEAT reads both operand bytes before checking the remaining
body range. Neither work charging nor repeat-count validation runs in this pass. -/
def repeatFrame (mem : Bytes) (r : Reader) : Option Frame := do
  let (count, a) ← Reader.byte? mem r
  let (length, b) ← Reader.byte? mem a
  let last := HeaderControl.loop.last count length
  let len := HeaderControl.loop.length count length
  let (body, rest) ← splitBody len.toNat b mem
  return .loop last body rest

private theorem byte_at {r : Reader} {mem : Bytes} {max : Nat}
    (h : r.Live mem max) : Reader.byte? mem r =
      (r.unread mem).head?.map (fun b => (b, r.skip 1)) := PolicyRead.byte_step h

private theorem tail_live {r : Reader} {mem tail : Bytes} {max : Nat} {b : UInt8}
    (h : r.Live mem max) (read : r.unread mem = b :: tail) :
    Aligned mem max (r.skip 1) tail := by
  refine ⟨Reader.skip_live h ?_, ?_⟩
  · rw [← Reader.unread_length h, read]; simp
  · rw [Reader.unread_skip, read]; rfl

theorem repeat_eq {r : Reader} {mem : Bytes} {max : Nat} (h : r.Live mem max) :
    repeatFrame mem r = frame 0x50 (r.unread mem) := by
  unfold repeatFrame
  rw [byte_at h]
  cases hc : r.unread mem with
  | nil => rfl
  | cons count rest =>
    have first := tail_live h hc
    simp only [List.head?_cons, Option.map_some, bind, Option.bind_some]
    rw [byte_at first.1, first.2]
    cases rest with
    | nil => rfl
    | cons length bytes =>
      have second := tail_live first.1 first.2
      simp only [List.head?_cons, Option.map_some, Option.bind_some]
      have args := Prod.mk.inj (HeaderControl.loop_args count length)
      rw [args.1, args.2, split_eq second.1, second.2]
      rfl

/-- The two bounds in enter_branch are ordered. The successful first bound
makes the 32-bit cast of the split exact throughout an admitted program. -/
private def branchBody (cond : UInt8) (headerSize yes no : Nat) (mem : Bytes)
    (r : Reader) : Option Frame := do
  guard (fits yes (r.len - r.pos))
  let split := (r.pos + yes) % 2^bounds.val.bits
  guard (fits no (r.len - split))
  let bytes := r.unread mem
  return .branch cond headerSize (bytes.take yes) ((bytes.drop yes).take no)
    ((bytes.drop yes).drop no)

private theorem branch_body_eq {mem : Bytes} {max : Nat} {r : Reader}
    (live : r.Live mem max) (narrow : max < 2^32) (cond : UInt8) (w yes no : Nat) :
    branchBody cond w yes no mem r = (do
      let (ys, rest) ← span yes (r.unread mem)
      let (ns, tail) ← span no rest
      return .branch cond w ys ns tail) := by
  have full := Reader.unread_length live
  have cursor := live.cursor
  have cap := live.fits
  have span_if (n : Nat) (xs : Bytes) : span n xs =
      if n ≤ xs.length then some (xs.take n, xs.drop n) else none := by
    by_cases enough : n ≤ xs.length
    · simp [span, enough]
    · have short := Nat.lt_of_not_ge enough
      simp [span, Nat.min_eq_right (Nat.le_of_lt short), Nat.ne_of_lt short, enough]
  unfold branchBody fits bounds
  simp only [ite_true, decide_eq_true_eq, span_if, full, guard, pure, bind]
  by_cases fits : yes ≤ r.len - r.pos
  · have small : r.pos + yes < 2^32 := by omega
    have cast : (r.pos + yes) % 2^32 = r.pos + yes :=
      Nat.mod_eq_of_lt small
    simp only [fits, ↓reduceIte, Option.bind_some, cast, List.length_drop, full, Nat.sub_sub]
    split <;> rfl
  · simp [fits]

private theorem bind_eq_of_rel {x : Option α} {y : Option β} {R : α → β → Prop}
    (h : Option.Rel R x y) (f : α → Option γ) (g : β → Option γ)
    (same : ∀ a b, R a b → f a = g b) : x.bind f = y.bind g := by
  cases h with
  | none => rfl
  | some h => exact same _ _ h

/-- The selector and both CompactSize operands come from the production
reader. The frame's header length is observed from the final physical cursor. -/
def branchFrame (mem : Bytes) (r : Reader) : Option Frame := do
  let (cond, a) ← Reader.byte? mem r
  let (yes, b) ← PolicyRead.compact? mem a
  let (no, c) ← PolicyRead.compact? mem b
  branchBody cond (2 + (c.pos - r.pos))
    (HeaderControl.branch.yes yes no) (HeaderControl.branch.no yes no) mem c

theorem branch_eq {r : Reader} {mem : Bytes} {max : Nat}
    (h : r.Live mem max) (narrow : max < 2^32) :
    branchFrame mem r = CPolicyFrame.framed 5 0x14 (r.unread mem) := by
  unfold branchFrame
  rw [byte_at h]
  cases hc : r.unread mem with
  | nil => rfl
  | cons cond sizes =>
    have first := tail_live h hc
    simp only [List.head?_cons, Option.map_some, bind, Option.bind_some, CPolicyFrame.framed]
    apply bind_eq_of_rel (compact_aligned first)
    rintro ⟨yes, b⟩ ⟨_, rest⟩ ⟨rfl, pos, aligned⟩
    apply bind_eq_of_rel (compact_aligned aligned)
    rintro ⟨no, c⟩ ⟨_, tail⟩ ⟨rfl, last, live, suffix⟩
    dsimp only at pos last suffix ⊢
    have args := Prod.mk.inj (HeaderControl.branch_args yes no)
    rw [args.1, args.2, branch_body_eq live narrow, suffix]
    dsimp [Reader.skip] at pos
    have widths : 2 + (c.pos - r.pos) = 3 + compactWidth yes + compactWidth no := by omega
    rw [widths]
    rfl

end RegScript.CSource.ScanControl
