import RegScript.NanoCompile
import RegScript.Wire

/-! Compile a bounded wire scan to a single bit-register body. Input rows
hold bytes in reverse wire order. A second row bank stores the result of
starting at each possible instruction boundary. Later boundaries are ready
before earlier instructions consult them; the input never selects code at
compile time. -/
namespace RegScript.NanoBase.CompiledScan
open Compile

abbrev File (rows : Nat) := Fin rows → UInt8

private def bits (s : File rows) : Compile.State rows 8 :=
  fun r i => (s r).toBitVec.getLsbD i.val

/-- One observation either yields an immediate outcome, follows an
already-scanned boundary, or consults a byte at a known input row. -/
private inductive Decision (rows : Nat) where
  | value (v : UInt8)
  | follow (r : Fin rows)
  | inspect (r : Fin rows) (i : Fin 8) (yes no : Decision rows)

private def answer (s : File rows) : Decision rows → UInt8
  | .value v => v
  | .follow r => s r
  | .inspect r i yes no => if (s r).toBitVec.getLsbD i then answer s yes else answer s no

private def emit (dst : Fin rows) : Decision rows → Program rows 8
  | .value v => .set dst (.literal v.toBitVec)
  | .follow r => .set dst (.copy r)
  | .inspect r i yes no => .branch (r,i) (emit dst yes) (emit dst no)

private def put (s : File rows) (r : Fin rows) (v : UInt8) : File rows :=
  fun q => if q = r then v else s q

private theorem emit_eq (dst : Fin rows) (s : File rows) (d : Decision rows) :
    eval (emit dst d) (pack (bits s)) = some (pack (bits (put s dst (answer s d)))) := by
  induction d with
  | value v =>
    simp only [emit,eval,view_pack,answer]
    congr 2
    funext r i
    change (if r = dst then v.toBitVec.getLsbD i else (s r).toBitVec.getLsbD i) = _
    by_cases same : r = dst <;> simp [bits,put,same]
  | follow src =>
    simp only [emit,eval,view_pack,answer]
    congr 2
    funext r i
    change (if r = dst then (s src).toBitVec.getLsbD i else (s r).toBitVec.getLsbD i) = _
    by_cases same : r = dst <;> simp [bits,put,same]
  | inspect r i yes no ihY ihN =>
    simp only [emit,eval,view_pack,bits,answer]
    split <;> assumption

/-- Status bytes: 0 invalid, 1 complete, 2 early success, 3 needs
structural decoding of a policy or REPEAT frame. -/
private def inRow (n : Nat) (i : Fin n) : Fin (2*n+1) := ⟨i, by omega⟩
private def outRow (n i : Nat) (h : i ≤ n) : Fin (2*n+1) := ⟨n+i, by omega⟩

private def next (i : Fin n) (width : Nat) : Decision (2*n+1) :=
  if width ≤ i.val then .follow (outRow n (i.val-width) (by omega)) else .value 0

/-- Drop whole subtrees of the byte dispatch when even the smallest
value with that prefix would exceed the enclosing operand range. -/
private def lookup (r : Fin rows) (max : Nat) (entry : Nat → Decision rows) :
    List (Fin 8) → Nat → Decision rows
  | [], base => if base ≤ max then entry base else .value 0
  | i::is, base =>
    if max < base * 2^(is.length+1) then .value 0 else
      .inspect r i (lookup r max entry is (2*base+1)) (lookup r max entry is (2*base))

private def matchBits (r : Fin rows) (bits : List (Fin 8)) (v : UInt8) (yes no : Decision rows) : Decision rows :=
  match bits with
  | [] => yes
  | i :: rest =>
    let tail := matchBits r rest v yes no
    if v.toBitVec.getLsbD i then .inspect r i tail no else .inspect r i no tail

private def vector (i : Fin n) (prefixLen : Nat) : Decision (2*n+1) :=
  if fits : prefixLen < i.val then
    let r := inRow n ⟨i.val-prefixLen-1,by omega⟩
    lookup r (i.val-prefixLen-1) (fun x => next i (prefixLen+1+x)) (List.finRange 8).reverse 0
  else .value 0

private def action (i : Fin n) (family : Nat) : Decision (2*n+1) :=
  match family with
  | 0 | 13 => next i 1
  | 1 => vector i 1
  | 2 | 8 | 15 => .value 2
  | 3 | 4 | 9 => next i 4
  | 5 => matchBits (inRow n i) [3,2,1,0] 0 (.value 3) (.value 2)
  | 6 => vector i 0
  | 7 => next i 5
  | 10 => next i 3
  | 11 => .value 3
  | 12 =>
    let eqOp := if has : 0 < i.val then
      matchBits (inRow n ⟨i.val-1,by omega⟩) (List.finRange 8) 255 (vector i 1) (next i 1)
      else .value 0
    matchBits (inRow n i) [3,2,1,0] 15 (.value 2) eqOp
  | 14 => vector i 4
  | _ => .value 0

private def step (i : Fin n) : Decision (2*n+1) :=
  lookup (inRow n i) 15 (action i) [7,6,5,4] 0

private def addr (b : UInt8) (bits : List (Fin 8)) (base : Nat) :=
  bits.foldl (fun x i => 2*x + (b.toBitVec.getLsbD i.val).toNat) base

private theorem prefix_le (b : UInt8) (is : List (Fin 8)) (base : Nat) :
    base*2^is.length ≤ addr b is base := by
  induction is generalizing base with
  | nil => simp [addr]
  | cons i is ih =>
    have h := ih (2*base+(b.toBitVec.getLsbD i).toNat)
    change _ ≤ addr b is (2*base+(b.toBitVec.getLsbD i).toNat)
    simp only [List.length_cons,Nat.pow_succ,Nat.add_mul] at *
    calc
      _ = (2*base)*2^is.length := by ac_rfl
      _ ≤ _ := Nat.le_add_right _ _
      _ ≤ _ := h

private theorem lookup_eq (r : Fin rows) (cap : Nat) (entry : Nat → Decision rows)
    (is : List (Fin 8)) (base : Nat) (s : File rows) :
    answer s (lookup r cap entry is base) =
      if addr (s r) is base ≤ cap then answer s (entry (addr (s r) is base)) else 0 := by
  induction is generalizing base with
  | nil => by_cases fits : base ≤ cap <;> simp [lookup,addr,fits,answer]
  | cons i is ih =>
    by_cases past : cap < base*2^(is.length+1)
    · have out := prefix_le (s r) (i::is) base
      simp only [List.length_cons] at out
      simp [lookup,past,answer,show ¬addr (s r) (i::is) base ≤ cap by omega]
    · simp only [lookup,past,if_false,answer]
      cases test : (s r).toBitVec.getLsbD i.val <;>
        simp only [test,Bool.false_eq_true,if_false,if_true,ih,addr,List.foldl_cons,
          Bool.toNat_false,Bool.toNat_true,Nat.add_zero] <;> rfl

private theorem matchBits_eq (r : Fin rows) (is : List (Fin 8)) (v : UInt8) (y n : Decision rows)
    (s : File rows) :
    answer s (matchBits r is v y n) =
      if is.all (fun i => (s r).toBitVec.getLsbD i.val == v.toBitVec.getLsbD i.val)
      then answer s y else answer s n := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases a : v.toBitVec.getLsbD i.val <;> cases b : (s r).toBitVec.getLsbD i.val <;>
      simp only [matchBits,a,if_false,if_true,answer,b,Bool.false_eq_true,ih,List.all_cons] <;> rfl

private theorem byteAddr (b : UInt8) : addr b (List.finRange 8).reverse 0 = b.toNat := by
  have all : ∀ i : Fin 256, addr i.val.toUInt8 (List.finRange 8).reverse 0 = i.val := by decide +kernel
  simpa using all b.toFin

private theorem familyAddr (b : UInt8) : addr b [7,6,5,4] 0 = b.toNat / 16 := by
  have all : ∀ i : Fin 256, addr i.val.toUInt8 [7,6,5,4] 0 = i.val/16 := by decide +kernel
  simpa using all b.toFin

private def outcome (s : File (2*n+1)) (i : Fin n) : Option Wire.Frame → UInt8
  | none => 0
  | some .success => 2
  | some (.op args _) => if h : args.length ≤ i.val then s (outRow n (i.val-args.length) (by omega)) else 0
  | _ => 3

private theorem fixed_eq (s : File (2*n+1)) (i : Fin n) (width : Nat) (bs : List UInt8)
    (len : bs.length = i.val) : answer s (next i width) = outcome s i (Wire.fixed width bs) := by
  by_cases fits : width ≤ i.val
  · simp [next, fits, Wire.fixed, Wire.span, len, Nat.min_eq_left fits, outcome, answer]
  · simp [next, fits, Wire.fixed, Wire.span, len, Nat.min_eq_right (Nat.le_of_not_ge fits),
      show i.val ≠ width by omega, outcome, answer]

private def Encoded (s : File (2*n+1)) (i : Fin n) (bs : List UInt8) :=
  ∀ j (h : j < i.val), bs[j]? = some (s (inRow n ⟨i.val-j-1,by omega⟩))

private theorem vector_eq (s : File (2*n+1)) (i : Fin n) (p : Nat) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (vector i p) = outcome s i (Wire.vector p bs) := by
  by_cases fits : p < i.val
  · let r := inRow n ⟨i.val-p-1,by omega⟩
    have atP : bs[p]? = some (s r) := enc p fits
    simp only [vector,fits,dif_pos,lookup_eq,byteAddr,Wire.vector,atP]
    change (if (s r).toNat ≤ i.val-p-1 then answer s (next i (p+1+(s r).toNat)) else 0) = _
    by_cases room : (s r).toNat ≤ i.val-p-1
    · simpa only [if_pos room] using fixed_eq s i (p+1+(s r).toNat) bs len
    · have long : ¬p+1+(s r).toNat ≤ i.val := by omega
      have h := fixed_eq s i (p+1+(s r).toNat) bs len
      rw [if_neg room]
      simpa [next,long,answer] using h
  · have out : bs[p]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [vector,Wire.vector,fits,out,answer,outcome]

private def tagMatch (is : List (Fin 8)) (b v : UInt8) :=
  is.all (fun i => b.toBitVec.getLsbD i.val == v.toBitVec.getLsbD i.val)

private theorem tags (h : UInt8) :
    (tagMatch (List.finRange 8) h 255 = decide (h = 255)) ∧
    (tagMatch [3,2,1,0] h 0 = decide (h.toNat%16 = 0)) ∧
    (tagMatch [3,2,1,0] h 15 = decide (h.toNat%16 = 15)) := by
  have all : ∀ i : Fin 256,
      tagMatch (List.finRange 8) i.val.toUInt8 255 = decide (i.val.toUInt8 = 255) ∧
      tagMatch [3,2,1,0] i.val.toUInt8 0 = decide (i.val%16 = 0) ∧
      tagMatch [3,2,1,0] i.val.toUInt8 15 = decide (i.val%16 = 15) := by decide +kernel
  simpa using all h.toFin

private theorem eqFrame (s : File (2*n+1)) (i : Fin n) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (if h : 0 < i.val then
      matchBits (inRow n ⟨i.val-1,by omega⟩) (List.finRange 8) 255 (vector i 1) (next i 1) else .value 0) =
    outcome s i (do
      let rhs::rest := bs | none
      if rhs != 255 then Wire.fixed 1 bs
      else
        let k::_ := rest | none
        Wire.fixed (2+k.toNat) bs) := by
  cases bs with
  | nil =>
    have z : i.val = 0 := by simpa using len.symm
    simp [z,answer,outcome]
  | cons b rest =>
    have pos : 0 < i.val := by simp at len; omega
    have found := enc 0 pos
    have first : s (inRow n ⟨i.val-1,by omega⟩) = b := by simpa using found.symm
    rw [dif_pos pos, matchBits_eq, first]
    have matchFF := (tags b).1
    unfold tagMatch at matchFF
    rw [matchFF]
    by_cases last : b = 255
    · subst b
      simp only [decide_true,if_true,bne_self_eq_false,Bool.false_eq_true,if_false]
      rw [vector_eq s i 1 (255::rest) len enc]
      cases rest <;> rfl
    · simpa [last] using fixed_eq s i 1 (b::rest) len

private def framed (s : File (2*n+1)) (i : Fin n) (h : UInt8) (bs : List UInt8) : UInt8 :=
  if h.toNat/16 = 11 ∨ h = 80 then 3 else outcome s i (Wire.frame h bs)

/-- Each emitted transition consults the same suffix as the wire framer.
A context-dependent header is handed back before any operand is consumed. -/
private theorem step_eq (s : File (2*n+1)) (i : Fin n) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (step i) = framed s i (s (inRow n i)) bs := by
  let h := s (inRow n i)
  have bound := h.toNat_lt
  rw [step, lookup_eq, familyAddr, if_pos (by omega : h.toNat /16 ≤ 15)]
  change answer s (action i (h.toNat/16)) = framed s i h bs
  have fixed := fun width => fixed_eq s i width bs len
  have ve := fun p => vector_eq s i p bs len enc
  have tag0 := (tags h).2.1
  have tag15 := (tags h).2.2
  have normal (v : Nat) (hv : v ≠ 5) (hh : h.toNat/16 = v) : h ≠ 80 := by
    intro eq; rw [eq] at hh; exact hv hh.symm
  have families : h.toNat/16=0 ∨ h.toNat/16=1 ∨ h.toNat/16=2 ∨ h.toNat/16=3 ∨
      h.toNat/16=4 ∨ h.toNat/16=5 ∨ h.toNat/16=6 ∨ h.toNat/16=7 ∨ h.toNat/16=8 ∨
      h.toNat/16=9 ∨ h.toNat/16=10 ∨ h.toNat/16=11 ∨ h.toNat/16=12 ∨
      h.toNat/16=13 ∨ h.toNat/16=14 ∨ h.toNat/16=15 := by omega
  rcases families with hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf
  all_goals first
    | (have hn := normal _ (by decide) hf
       simp [action, framed, Wire.frame, hf, hn, answer, outcome, fixed, ve])
    | skip
  all_goals try (simp [action,framed,hf]; done)
  · have low : h.toNat%16 = 0 ↔ h = 80 := by
      rw [← UInt8.toNat_inj]
      change h.toNat%16=0 ↔ h.toNat=80
      omega
    unfold tagMatch at tag0
    simp only [hf,action,matchBits_eq]
    change (if (([3,2,1,0] : List (Fin 8)).all fun i => h.toBitVec.getLsbD i.val == (0 : UInt8).toBitVec.getLsbD i.val) then _ else _) = _
    rw [tag0]
    by_cases eq : h = 80
    · simp [framed,eq,answer]
    · simp [framed,Wire.frame,hf,eq,answer,low,outcome]
  · have low : h.toNat%16 = 15 ↔ h = 207 := by
      rw [← UInt8.toNat_inj]
      change h.toNat%16=15 ↔ h.toNat=207
      omega
    unfold tagMatch at tag15
    simp only [matchBits_eq]
    change (if (([3,2,1,0] : List (Fin 8)).all fun i => h.toBitVec.getLsbD i.val == (15 : UInt8).toBitVec.getLsbD i.val) then _ else _) = _
    rw [tag15]
    by_cases eq : h = 207
    · simp [eq,answer]
    · simp [eq,low,outcome,eqFrame s i bs len enc]
      cases bs with
      | nil => rfl
      | cons rhs tail =>
        by_cases lit : rhs = 255 <;> cases tail <;> simp [lit]

private def stages (n : Nat) : (k : Nat) → k ≤ n → Program (2*n+1) 8
  | 0, _ => .set (outRow n 0 (by omega)) (.literal 1)
  | k+1,h => .seq (stages n k (by omega)) (emit (outRow n (k+1) h) (step ⟨k,by omega⟩))

private def reference (n : Nat) (s : File (2*n+1)) : (k : Nat) → k ≤ n → File (2*n+1)
  | 0, _ => put s (outRow n 0 (by omega)) 1
  | k+1,h =>
    let prev := reference n s k (by omega)
    put prev (outRow n (k+1) h) (answer prev (step ⟨k,by omega⟩))

private theorem stages_eq (n : Nat) (s : File (2*n+1)) (k : Nat) (h : k ≤ n) :
    eval (stages n k h) (pack (bits s)) = some (pack (bits (reference n s k h))) := by
  induction k with
  | zero => exact emit_eq _ s (.value 1)
  | succ k ih => simp only [stages,reference,eval,ih,Option.bind_some,emit_eq]

private def tail (s : File (2*n+1)) (i : Fin n) : List UInt8 :=
  List.ofFn fun j : Fin i.val => s (inRow n ⟨i.val-j.val-1,by omega⟩)

private theorem tail_encoded (s : File (2*n+1)) (i : Fin n) : Encoded s i (tail s i) := by
  intro j h
  simp [tail,h]

/-- Byte model for the compiled table. Each row uses the upstream wire
framer and a previously computed suffix observation for a complete op. -/
def wireTable (n : Nat) (s : File (2*n+1)) : (k : Nat) → k ≤ n → File (2*n+1)
  | 0, _ => put s (outRow n 0 (by omega)) 1
  | k+1,h =>
    let prev := wireTable n s k (by omega)
    let i : Fin n := ⟨k,by omega⟩
    put prev (outRow n (k+1) h) (framed prev i (prev (inRow n i)) (tail prev i))

private theorem reference_eq (n : Nat) (s : File (2*n+1)) (k : Nat) (h : k ≤ n) :
    reference n s k h = wireTable n s k h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [reference,wireTable,ih]
    congr 1
    apply step_eq
    · simp [tail]
    · apply tail_encoded

def program (n : Nat) := lower (stages n n (Nat.le_refl _))

/-- Correct on arbitrary input bytes and arbitrary initial scratch rows.
The entire boundary table, including the result at wire offset zero, is
present in the single final scalar frame. -/
theorem program_eq (n : Nat) (s : File (2*n+1)) :
    run (program n) (pack (bits s)) = some (pack (bits (wireTable n s n (Nat.le_refl _)))) := by
  rw [program, lower_correct, stages_eq,reference_eq]

inductive Result where
  | invalid | complete | success | needsContext
  deriving DecidableEq, Repr

private def readResult (f : Frame ((2*n+1)*8)) : Result :=
  let row := outRow n n (Nat.le_refl n)
  if f (wire row (1 : Fin 8)) then
    if f (wire row (0 : Fin 8)) then .needsContext else .success
  else if f (wire row (0 : Fin 8)) then .complete else .invalid

private def inputs (bytes : List UInt8) : File (2*bytes.length+1) := fun r =>
  if r.val < bytes.length then bytes[bytes.length-1-r.val]?.getD 0 else 0

def scan (bytes : List UInt8) : Result :=
  ((run (program bytes.length) (pack (bits (inputs bytes)))).map readResult).getD .invalid

theorem scan_eq (bytes : List UInt8) :
    scan bytes = readResult (pack (bits (wireTable bytes.length (inputs bytes) bytes.length (Nat.le_refl _)))) := by
  simp only [scan,program_eq,Option.map_some,Option.getD_some]

#guard scan [0x00, 0x20] == .complete
#guard scan [0xc0, 255, 2, 0x20] == .invalid
#guard scan [0x60, 2, 0x50, 0xb0, 0x20, 0x00] == .success
#guard scan [0x50, 0, 1, 0x20] == .needsContext

end RegScript.NanoBase.CompiledScan
