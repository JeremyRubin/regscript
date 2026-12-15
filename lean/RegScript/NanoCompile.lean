import RegScript.NanoAddress

/-! A bounded word machine compiled to one bit-register NanoBase body.
Addresses, operands and loop flags live in the frame throughout execution.
Only the layout, instruction tree and loop limits enter compilation. -/
namespace RegScript.NanoBase.Compile

abbrev State (rows width : Nat) := Fin rows → Fin width → Bool
abbrev Bit (rows width : Nat) := Fin rows × Fin width

def wire (r : Fin rows) (i : Fin width) : Fin (rows*width) :=
  ⟨r.val*width+i.val, by
    calc
      _ < (r.val+1)*width := by rw [Nat.add_mul]; simp
      _ ≤ _ := Nat.mul_le_mul_right width r.isLt⟩

theorem wire_inj (r q : Fin rows) (i j : Fin width) :
    wire r i = wire q j ↔ r = q ∧ i = j := by
  constructor
  · intro eq
    have e := congrArg Fin.val eq
    change r.val*width+i.val = q.val*width+j.val at e
    have step (a b : Nat) (h : a < b) : a*width+width ≤ b*width := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right width h
    have same : r = q := by
      apply Fin.ext
      rcases Nat.lt_trichotomy r.val q.val with lt | eq | gt
      · have := step _ _ lt; omega
      · exact eq
      · have := step _ _ gt; omega
    subst q
    exact ⟨rfl, Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩; rfl

def view (f : Frame (rows*width)) : State rows width := fun r i => f (wire r i)

def pack (s : State rows width) : Frame (rows*width) := fun j =>
  have positive : 0 < width := by
    cases width with
    | zero => have := j.isLt; simp at this
    | succ w => omega
  s ⟨j.val/width, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, j.isLt])⟩
    ⟨j.val%width, Nat.mod_lt _ positive⟩

theorem pack_view (f : Frame (rows*width)) : pack (view f) = f := by
  funext j
  unfold pack view
  apply congrArg f
  apply Fin.ext
  simp [wire, Nat.div_add_mod, Nat.mul_comm]

theorem view_pack (s : State rows width) : view (pack s) = s := by
  funext r i
  have hp : 0 < width := Nat.zero_lt_of_lt i.isLt
  simp [pack, view, wire, Nat.mod_eq_of_lt i.isLt,
    Nat.mul_comm r.val width, Nat.add_comm _ i.val, Nat.add_mul_div_left,
    hp, Nat.div_eq_of_lt i.isLt]

/-- Row operations take all operands from the input state. Equal destination
and source rows are supported because distinct lanes have distinct wires. -/
inductive WordOp (rows width : Nat)
  | literal (bits : BitVec width)
  | copy (src : Fin rows)
  | nand (a b : Fin rows)

private def word (op : WordOp rows width) (s : State rows width) (i : Fin width) : Bool :=
  match op with
  | .literal bits => bits.getLsbD i.val
  | .copy r => s r i
  | .nand a b => !(s a i && s b i)

private def one (dst : Fin rows) (i : Fin width) : WordOp rows width → Body (rows*width)
  | .literal bits => .literal (wire dst i) (bits.getLsbD i.val)
  | .copy r => copyBit (wire dst i) (wire r i)
  | .nand a b => .nand (wire dst i) (wire a i) (wire b i)

private theorem one_eq (dst : Fin rows) (i : Fin width) (op : WordOp rows width) (f : Frame (rows*width)) :
    run (one dst i op) f =
      some (fun j => if j = wire dst i then word op (view f) i else f j) := by
  cases op <;> simp [one, word, run, copyBit_eq, view]

private def writeLanes (dst : Fin rows) (op : WordOp rows width) :
    List (Fin width) → Body (rows*width)
  | [] => .skip
  | i::is => .seq (one dst i op) (writeLanes dst op is)

private theorem write_eq (dst : Fin rows) (op : WordOp rows width) (is : List (Fin width))
    (unique : is.Nodup) (f : Frame (rows*width)) :
    (run (writeLanes dst op is) f).map view =
      some (fun r j => if r = dst ∧ j ∈ is then word op (view f) j else view f r j) := by
  induction is generalizing f with
  | nil => simp [writeLanes, run]
  | cons i is ih =>
    have ⟨fresh, nd⟩ := List.nodup_cons.mp unique
    simp only [writeLanes, run, one_eq, Option.bind_some, ih nd]
    congr 1
    funext r j
    by_cases same : r = dst <;> by_cases first : j = i <;> by_cases mem : j ∈ is
    all_goals first
      | subst j; contradiction
      | cases op <;> simp_all [view, word, wire_inj]

/-- The table maps permitted row addresses to storage, including holes. -/
structure Address (rows width : Nat) where
  bits : List (Bit rows width)
  table : Array (Option (Fin rows))

private def Address.row? (a : Address rows width) (i : Nat) := a.table[i]?.join

private def Address.index (a : Address rows width) (s : State rows width) : Nat :=
  a.bits.foldl (fun n p => 2*n + (s p.1 p.2).toNat) 0

/-- A whole out-of-range prefix is a single reject instruction. For a
64-bit address and four rows, the compiler never constructs 2^64 leaves. -/
private def selectRows (cap : Nat) (entry : Nat → Body n) : List (Fin n) → Nat → Body n
  | [], base => if base < cap then entry base else .reject
  | r::rest, base =>
    if cap ≤ base * 2^(rest.length+1) then .reject else
      .branch r (selectRows cap entry rest (2*base+1)) (selectRows cap entry rest (2*base))

private theorem minAddress (bits : List (Fin n)) (base : Nat) (f : Frame n) :
    base * 2^bits.length ≤ address bits base f := by
  induction bits generalizing base with
  | nil => simp [address]
  | cons r rest ih =>
    have h := ih (2*base + (f r).toNat)
    change _ ≤ address rest (2*base + (f r).toNat) f
    simp only [List.length_cons, Nat.pow_succ, Nat.add_mul] at *
    calc
      _ = (2*base)*2^rest.length := by ac_rfl
      _ ≤ _ := Nat.le_add_right _ _
      _ ≤ _ := h

private theorem selectRows_eq (bits : List (Fin n)) (base cap : Nat) (entry : Nat → Body n)
    (f : Frame n) : run (selectRows cap entry bits base) f =
      if address bits base f < cap then run (entry (address bits base f)) f else none := by
  induction bits generalizing base with
  | nil => by_cases h : base < cap <;> simp [selectRows, address, h, run]
  | cons r rest ih =>
    by_cases gone : cap ≤ base * 2^(rest.length+1)
    · have h := (minAddress (r::rest) base f)
      have out : ¬address (r::rest) base f < cap := by simp only [List.length_cons] at h; omega
      simp [selectRows, gone, run, out]
    · cases b : f r <;> simp [selectRows, gone, run, ih, address, b] <;> rfl

private def Address.dispatch (a : Address rows width) (k : Fin rows → Body (rows*width)) :=
  selectRows a.table.size (fun idx => ((a.row? idx).map k).getD .reject)
    (a.bits.map fun p => wire p.1 p.2) 0

private theorem dispatch_eq (a : Address rows width) (f : Frame (rows*width)) (k) :
    run (a.dispatch k) f = (a.row? (a.index (view f))).bind (fun r => run (k r) f) := by
  unfold Address.dispatch
  rw [selectRows_eq]
  rw [show address (a.bits.map fun p => wire p.1 p.2) 0 f = a.index (view f) by
    simp [address, Address.index, view, List.foldl_map]]
  by_cases ok : a.index (view f) < a.table.size
  · rw [if_pos ok]
    change run (((a.row? (a.index (view f))).map k).getD .reject) f = _
    cases a.row? (a.index (view f)) <;> rfl
  · simp [ok, Address.row?]


inductive Program (rows width : Nat)
  | set (dst : Fin rows) (op : WordOp rows width)
  | load (dst : Fin rows) (src : Address rows width)
  | store (dst : Address rows width) (src : Fin rows)
  | skip | reject
  | seq (first next : Program rows width)
  | branch (flag : Bit rows width) (yes no : Program rows width)
  | repeatN (bound : Nat) (body : Program rows width)

/-- A length or cursor condition lives in the frame and is reevaluated
after each iteration. The static limit bounds work. A still-set flag
at exhaustion rejects instead of silently accepting a partial result. -/
def Program.whileBound (limit : Nat) (flag : Bit rows width) (body : Program rows width) :
    Program rows width :=
  .seq (.repeatN limit (.branch flag body .skip)) (.branch flag .reject .skip)

private def assign (dst : Fin rows) (op : WordOp rows width) (s : State rows width) : State rows width :=
  fun r i => if r = dst then word op s i else s r i

def eval : Program rows width → Frame (rows*width) → Option (Frame (rows*width))
  | .set d op, f => some (pack (assign d op (view f)))
  | .load d a, f => (a.row? (a.index (view f))).map fun r => pack (assign d (.copy r) (view f))
  | .store a r, f => (a.row? (a.index (view f))).map fun d => pack (assign d (.copy r) (view f))
  | .skip, f => some f
  | .reject, _ => none
  | .seq p q, f => (eval p f).bind (eval q)
  | .branch flag yes no, f => if view f flag.1 flag.2 then eval yes f else eval no f
  | .repeatN bound p, f => bound.foldM (fun _ _ st => eval p st) f

def lower : Program rows width → Body (rows*width)
  | .set d op => writeLanes d op (List.finRange width)
  | .load d a => a.dispatch fun r => writeLanes d (.copy r) (List.finRange width)
  | .store a r => a.dispatch fun d => writeLanes d (.copy r) (List.finRange width)
  | .skip => .skip
  | .reject => .reject
  | .seq p q => .seq (lower p) (lower q)
  | .branch f yes no => .branch (wire f.1 f.2) (lower yes) (lower no)
  | .repeatN bound p => .repeatN bound (lower p)


private theorem writeAll (d : Fin rows) (op : WordOp rows width) (f : Frame (rows*width)) :
    run (writeLanes d op (List.finRange width)) f = some (pack (assign d op (view f))) := by
  have h := write_eq d op _ (List.nodup_finRange width) f
  have h' := congrArg (Option.map pack) h
  unfold assign
  simpa [Option.map_map, Function.comp_def, pack_view, List.mem_finRange] using h'

/-- Compilation commutes with evaluation, including rejection and the
complete final frame. Code generation only sees the program. -/
theorem lower_correct (p : Program rows width) : run (lower p) = eval p := by
  induction p with
  | set d op => funext f; exact writeAll d op f
  | load d a =>
    funext f
    rw [lower, dispatch_eq, eval]
    cases a.row? (a.index (view f)) <;> simp [writeAll]
  | store a r =>
    funext f
    rw [lower, dispatch_eq, eval]
    cases a.row? (a.index (view f)) <;> simp [writeAll]
  | skip | reject => rfl
  | seq p q hp hq => funext f; simp only [lower, run, eval, hp, hq]
  | branch f y n hy hn => funext s; simp only [lower, run, eval, hy, hn, view]; rfl
  | repeatN bound p ih => funext f; simp only [lower, run, eval, ih]

end RegScript.NanoBase.Compile

