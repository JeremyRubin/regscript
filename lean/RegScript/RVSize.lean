import RegScript.RVFrame
import RegScript.RVLinkedImages
import RegScript.RVPrefixMemory
import RegScript.ZstdABI

/-! `z16_size` uses a 48-byte frame. The Input lives at frame+16,
the tape pointer at frame+8 and the saved s0 and ra at +32 and +40. -/
namespace RegScript.RVSize
open RV64 Zstd
open WordEncoding (Byte)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def code := loadLinked z16SizeBytes 0

private theorem prefix_at : embedded (load readPrefixBytes 0) code 20 = true := by decide +kernel

private def enter (m : Alu) (s : Registers) (frame : Nat) :=
  let r := put (put s 2 frame) 8 (m.plus (s 12) 0)
  let r := put (put r 10 (m.plus frame 16)) 11 (m.plus frame 8)
  put (put r 1 (address 8)) 1 (address 10)

private theorem prologue (m : Alu) (s : Registers) :
    execute m code 101 0 s =
      let f := m.plus (s 2) (2^64-48)
      .write 8 (m.plus f 40) (s 1) <| .write 8 (m.plus f 32) (s 8) <|
      .write 8 (m.plus f 16) (s 10) <| .write 8 (m.plus f 24) (s 11) <|
        dispatch code.length (jalrTarget (address 8) 48) (enter m s f) (execute m code 91) := by rfl

private theorem jump (s : Registers) :
    dispatch code.length (jalrTarget (address 8) 48) s (execute rv code 91) =
      execute rv code 91 20 s := by
  rw [dispatch, if_neg (by decide +kernel), if_pos (by decide +kernel)]
  rfl

private def test (s : Registers) :=
  let a := sltu 0 (s 10)
  let b := sltu 0 (s 8)
  put (put (put s 11 a) 12 b) 11 (b &&& a)

private theorem check_size (s : Registers) (k : Nat) :
    execute rv code (k+5) 10 s =
      if (sltu 0 (s 8) &&& sltu 0 (s 10)) = 0 then execute rv code (k+1) 15 (test s)
      else .write 8 (add (s 8) 0) (s 10) (execute rv code k 15 (test s)) := by rfl

private def leave (s : Registers) (ra fp : Nat) :=
  let r := put (put (put s 10 (add (s 11) 0)) 1 ra) 8 fp
  put r 2 (add (s 2) 48)

private theorem epilogue (s : Registers) (k : Nat) :
    execute rv code (k+5) 15 s =
      .read 8 (add (s 2) 40) fun ra =>
      .read 8 (add (s 2) 32) fun fp =>
        dispatch code.length (jalrTarget ra 0) (leave s ra fp) (execute rv code k) := by rfl

private def restore (regs : Registers) (frame : Nat) : List Event :=
  [.read 8 (frame+40) (regs 1), .read 8 (frame+32) (regs 8)]

private theorem exit (regs s : Registers) (frame flag k : Nat)
    (ra : ReturnAddress 109 (regs 1)) (fp : regs 8 < 2^64) (sp : regs 2 = frame+48)
    (stack : frame+48 < 2^64) (here : s 2 = frame) (save : Untouched regs s)
    (result : s 11 = flag) (small : flag ≤ 1) (fuel : 5 ≤ k) :
    (execute rv code k 15 s).reaches (restore regs frame) (Returned regs flag) := by
  rw [show k = k-5+5 by omega, epilogue]
  have plus (n : Nat) (h : n ≤ 48) : add (s 2) n = frame+n := by
    rw [here, add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, plus 40 (by decide), ra.fits, rfl, plus 32 (by decide), fp, ?_⟩
  let final := leave s (regs 1) (regs 8)
  have clean : Untouched regs final := by
    unfold final leave
    repeat first | exact save | refine Untouched.update ?_ (by decide)
  have done : Preserved regs final := clean.restore rfl ((plus 48 (by decide)).trans sp.symm) rfl
  refine return_to_caller (s := final) ra done ?_ _
  change add (s 11) 0 = flag
  rw [result, add, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

private def accepted (out size : Nat) : Option Nat :=
  if out ≠ 0 ∧ size ≠ 0 then some size else none

private def finishEvents (regs : Registers) (frame out : Nat) (result : Option Nat) :=
  match result with
  | none => restore regs frame
  | some size => .write 8 out size :: restore regs frame

private theorem finish (regs s : Registers) (frame out size k : Nat)
    (ra : ReturnAddress 109 (regs 1)) (fp : regs 8 < 2^64) (sp : regs 2 = frame+48)
    (stack : frame+48 < 2^64) (dst : out+8 ≤ 2^64)
    (here : s 2 = frame) (dest : s 8 = out) (save : Untouched regs s)
    (result : s 10 = size) (fuel : 10 ≤ k) :
    let parsed := accepted out size
    (execute rv code k 10 s).reaches (finishEvents regs frame out parsed)
      (Returned regs (if parsed.isSome then 1 else 0)) := by
  have keep : Untouched regs (test s) := by
    unfold test
    repeat first | exact save | refine Untouched.update ?_ (by decide)
  have flag : test s 11 = (sltu 0 (s 8) &&& sltu 0 (s 10)) := rfl
  dsimp only
  rw [show k = k-5+5 by omega, check_size, dest, result]
  rw [dest, result] at flag
  have branch : (sltu 0 out &&& sltu 0 size) = if out ≠ 0 ∧ size ≠ 0 then 1 else 0 := by
    by_cases a : out = 0 <;> by_cases b : size = 0 <;> simp [sltu, a, b, Nat.pos_of_ne_zero]
  rw [branch, accepted]
  rw [branch] at flag
  by_cases ok : out ≠ 0 ∧ size ≠ 0
  · rw [if_pos ok] at flag
    simp only [if_pos ok, ↓reduceIte, Nat.one_ne_zero, finishEvents, Option.isSome_some]
    refine ⟨rfl, ?_, rfl, exit regs (test s) frame 1 _ ra fp sp stack here keep flag (by decide) (by omega)⟩
    simp [add]; omega
  · rw [if_neg ok] at flag
    simp only [ok, ↓reduceIte, finishEvents, Option.isSome_none, Bool.false_eq_true]
    exact exit regs (test s) frame 0 _ ra fp sp stack here keep flag (by decide) (by omega)

def query (body : List Byte) (base out : Nat) :=
  Native.sizeABI (if base = 0 then none else some body) (out != 0)

private def decoded (body : List Byte) (base : Nat) :=
  if base = 0 then 0 else ((Native.readPrefix body).map Prefix.size).getD 0

private theorem query_eq (body : List Byte) (base out : Nat) :
    query body base out = accepted out (decoded body base) := by
  have check (size : Nat) :
      (do guard (RestrictedC.sizeQuery.accept (size != 0) (out != 0))
          return size) = accepted out size := by
    by_cases a : out = 0 <;> by_cases b : size = 0 <;>
      simp [RestrictedC.sizeQuery, RestrictedC.SizeCheck.accept, guard, a, b,
        accepted, failure, Alternative.failure]
  unfold query Native.sizeABI decoded
  by_cases null : base = 0
  · rw [if_pos null, if_pos null]
    exact check 0
  · rw [if_neg null, if_neg null]
    exact check _

def events (regs : Registers) (frame base out : Nat) (body : List Byte) :=
  .write 8 (frame+40) (regs 1) :: .write 8 (frame+32) (regs 8) ::
  .write 8 (frame+16) base :: .write 8 (frame+24) body.length ::
    (RVPrefix.events body (frame+16) (frame+8) base ++
      finishEvents regs frame out (query body base out))

def args (regs : Registers) (base length out : Nat) :=
  put (put (put regs 10 base) 11 length) 12 out

/-- The linked entry calls the embedded prefix reader at word 20,
resumes at word 10, conditionally writes the decoded size, and
returns through the original ra with all saved registers restored. -/
theorem call_size (regs : Registers) (frame base out : Nat) (body : List Byte)
    (ra : ReturnAddress 109 (regs 1)) (fp : regs 8 < 2^64) (sp : regs 2 = frame+48)
    (stack : frame+48 < 2^64) (dst : out+8 ≤ 2^64) (room : base+body.length < 2^64) :
    (linked z16SizeBytes 101 (args regs base body.length out)).reaches
      (events regs frame base out body)
      (Returned regs (if (query body base out).isSome then 1 else 0)) := by
  let start := args regs base body.length out
  let callee := enter rv start frame
  have f : rv.plus (start 2) (2^64-48) = frame := by
    change add (regs 2) _ = _
    rw [sp, add]
    omega
  have plus (i : Nat) (hi : i ≤ 48) : rv.plus frame i = frame+i := Nat.mod_eq_of_lt (by omega)
  have keep : Untouched regs callee := by
    unfold callee enter start args
    repeat first | exact .refl _ | refine Untouched.update ?_ (by decide)
  have a : callee 10 = frame+16 := plus 16 (by decide)
  have b : callee 11 = frame+8 := plus 8 (by decide)
  have dest : callee 8 = out := by change add out 0 = out; simp [add]; omega
  have read := RVPrefix.call_read_prefix callee body (ptr := frame+16) (tape := frame+8)
    (by omega) (by omega) room
  rw [call, put_same a, put_same b] at read
  change (execute rv code 101 0 start).reaches _ _
  rw [prologue]
  simp only [f, jump, events, query_eq]
  refine ⟨rfl, plus 40 (by decide), rfl, rfl, plus 32 (by decide), rfl,
    rfl, plus 16 (by decide), rfl, rfl, plus 24 (by decide), rfl, ?_⟩
  refine compose_call (spare := 10) (pc := 10) prefix_at read rfl
    (by decide +kernel) (by decide) ?_
  intro s k fuel safe size
  exact finish regs s frame out (decoded body base) k ra fp sp stack dst
    (safe 2 rfl) ((safe 8 rfl).trans dest) (keep.call safe) size fuel

private theorem bounds {body : List Byte} {base out size : Nat}
    (ok : query body base out = some size) : out ≠ 0 ∧ size < 2^64 := by
  rw [query, Native.sizeABI_eq] at ok
  by_cases dst : out = 0
  · simp [guard, dst, failure, Alternative.failure] at ok
  by_cases src : base = 0
  · simp [guard, src, dst] at ok
  simp [guard, dst, src, Option.bind_eq_some_iff] at ok
  obtain ⟨pref, valid, rfl⟩ := ok
  have := (prefix_bounds valid).2.1
  exact ⟨dst, by omega⟩

private theorem apart (m : RAM) (p v q : Nat) (sep : p+8 ≤ q ∨ q+8 ≤ p) :
    readLE (storeLE m 8 p v) 8 q = readLE m 8 q :=
  read_same _ _ fun i lo hi => store_outside _ _ _ _ _ (by omega)

/-- The optional store is the only modification outside the used
part of the frame. Rejection leaves the destination unchanged. -/
def post (frame out : Nat) (parsed : Option Nat) (before after : RAM) :=
  (∀ size, parsed = some size → readLE after 8 out = size) ∧
  ∀ p, (p < frame+8 ∨ frame+48 ≤ p) →
    (parsed = none ∨ p < out ∨ out+8 ≤ p) → after p = before p

private theorem final_memory (regs : Registers) (frame base out : Nat) (body : List Byte)
    (mem mid : RAM) (dst : out = 0 ∨ frame+48 ≤ out ∨ out+8 ≤ frame)
    (ra : readLE mid 8 (frame+40) = regs 1) (fp : readLE mid 8 (frame+32) = regs 8)
    (outside : ∀ p, p < frame+8 ∨ frame+48 ≤ p → mid p = mem p) :
    let result := query body base out
    let last := finishEvents regs frame out result
    consistent last mid ∧ post frame out result mem (applyStores last mid) := by
  dsimp only
  cases h : query body base out with
  | none =>
    exact ⟨⟨ra, fp, trivial⟩, fun _ impossible => by contradiction, fun p hp _ => outside p hp⟩
  | some size =>
    have ⟨nonnull, small⟩ := bounds h
    have sep := dst.resolve_left nonnull
    simp only [finishEvents, restore, consistent, applyStores, post]
    refine ⟨⟨?_, ?_, trivial⟩, ?_, ?_⟩
    · rw [apart _ _ _ _ (by omega), ra]
    · rw [apart _ _ _ _ (by omega), fp]
    · intro value eq
      cases eq
      exact read_store _ _ _ _ small
    · intro p hp ho
      rw [store_outside _ _ _ _ _ (ho.resolve_left (by simp)), outside _ hp]

theorem memory (regs : Registers) (frame base out : Nat) (body : List Byte) {mem : RAM}
    (ra : regs 1 < 2^64) (fp : regs 8 < 2^64) (room : base+body.length < 2^64)
    (dst : out = 0 ∨ frame+48 ≤ out ∨ out+8 ≤ frame)
    (src : base = 0 ∨ frame+48 ≤ base ∨ base+body.length ≤ frame)
    (backing : base ≠ 0 → ∀ i b, body[i]? = some b → (mem (base+i)).toNat = b.toNat) :
    consistent (events regs frame base out body) mem ∧
    post frame out (query body base out) mem (applyStores (events regs frame base out body) mem) := by
  let saved := storeLE (storeLE mem 8 (frame+40) (regs 1)) 8 (frame+32) (regs 8)
  let init := storeLE (storeLE saved 8 (frame+16) base) 8 (frame+24) body.length
  have outside (p : Nat) (h : p < frame+16 ∨ frame+48 ≤ p) : init p = mem p := by
    simp (disch := omega) only [init, saved, store_outside]
  have input : readLE init 8 (frame+16) = base := by
    simp (disch := omega) only [init, apart, read_store]
  let reads := RVPrefix.events body (frame+16) (frame+8) base
  let mid := applyStores reads init
  have valid : consistent reads init ∧
      ∀ p, p < frame+8 ∨ frame+32 ≤ p → mid p = init p := by
    unfold mid reads
    by_cases null : base = 0
    · rw [RVPrefix.events.eq_def, if_pos null]
      exact ⟨⟨input, trivial⟩, fun _ _ => rfl⟩
    have sep := src.resolve_left null
    have len : readLE init 8 (frame+16+8) = body.length := read_store _ _ _ _ (by omega)
    have bytes (i : Nat) (b : Byte) (h : body[i]? = some b) :
        (init (base+i)).toNat = b.toNat := by
      have bound := List.getElem?_eq_some_iff.mp h
      obtain ⟨hi, _⟩ := bound
      rw [outside _ (by omega)]
      exact backing null i b h
    have ⟨ok, same⟩ := RVPrefix.memory body (frame+16) (frame+8) base room
      (by omega) (by omega) (by omega) input len bytes
    exact ⟨ok, fun p hp => same p (by omega) (by omega)⟩
  have reload (a : Nat) (high : frame+32 ≤ a) :
      readLE mid 8 a = readLE init 8 a :=
    read_same _ _ fun i lo _ => valid.2 i (by omega)
  have link : readLE mid 8 (frame+40) = regs 1 := by
    rw [reload _ (by omega)]
    simp (disch := omega) only [init, saved, apart, read_store]
  have savedFP : readLE mid 8 (frame+32) = regs 8 := by
    rw [reload _ (by omega)]
    simp (disch := omega) only [init, saved, apart, read_store]
  have final := final_memory regs frame base out body mem mid dst link savedFP
    (fun p hp => (valid.2 p (by omega)).trans (outside p (by omega)))
  simp only [events, consistent, applyStores, consistent_append, stores_append]
  exact ⟨⟨valid.1, final.1⟩, final.2⟩

/-- Run the caller and callee against RAM. No preinitialized frame
or externally supplied load transcript is needed. -/
theorem drive_size (regs : Registers) (frame base out : Nat) (body : List Byte) {mem : RAM}
    (ra : ReturnAddress 109 (regs 1)) (fp : regs 8 < 2^64) (sp : regs 2 = frame+48)
    (stack : frame+48 < 2^64) (dst : out+8 ≤ 2^64) (room : base+body.length < 2^64)
    (output : out = 0 ∨ frame+48 ≤ out ∨ out+8 ≤ frame)
    (src : base = 0 ∨ frame+48 ≤ base ∨ base+body.length ≤ frame)
    (backing : base ≠ 0 → ∀ i b, body[i]? = some b → (mem (base+i)).toNat = b.toNat) :
    let result := query body base out
    let run := (linked z16SizeBytes 101 (args regs base body.length out)).drive mem
    Returned regs (if result.isSome then 1 else 0) run.1 ∧ post frame out result mem run.2 := by
  obtain ⟨ok, effects⟩ := memory regs frame base out body ra.fits fp room output src backing
  have trace := call_size regs frame base out body ra fp sp stack dst room
  obtain ⟨ret, stores⟩ := reaches_drive trace ok
  exact ⟨ret, stores.symm ▸ effects⟩

end RegScript.RVSize
