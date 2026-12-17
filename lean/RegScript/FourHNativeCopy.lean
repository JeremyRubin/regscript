import Lean
import RegScript.FourH

/-! Refinement of the C++ disjoint memcpy schedule to byte-at-a-time
back references. Addresses are byte indices into the caller's output span.
The decoder checks a positive distance at most the initialized length and
that the entire match fits its admitted output. -/
namespace RegScript.FourHNative

/-- Query the same C++ translation unit compiled by the transport tests.
Setting REGSCRIPT_CLANG selects the host Clang. -/
def cppAst (mode name file : String) : IO String := do
  let here := System.FilePath.mk file
  let here ← if ← here.pathExists then pure here
    else Lean.findLean (← Lean.getSrcSearchPath) `RegScript.FourHNativeCopy
  let source := here.parent.get! / ".." / ".." / "studies" / "stark" / "ladder" / "four_h.cpp"
  let clang := (← IO.getEnv "REGSCRIPT_CLANG").getD "/usr/bin/clang"
  let p ← IO.Process.output {
    cmd := clang
    env := #[("DYLD_LIBRARY_PATH", none), ("DYLD_FALLBACK_LIBRARY_PATH", none)]
    args := #["-x", "c++", "-std=c++17", "-fsyntax-only", "-Xclang", mode,
              "-Xclang", "-ast-dump-filter", "-Xclang", name, source.toString] }
  unless p.exitCode == 0 do throw <| IO.userError s!"Clang failed to import {name}: {p.stderr}"
  return p.stdout

/-- Clang's complete printed declaration, including its body. -/
def cppDeclaration (name file : String) : IO String := do
  let output ← cppAst "-ast-print" name file
  let bodies := (("\n" ++ output).splitOn "\nPrinting ").filterMap fun entry => do
    let heading :: rest := entry.splitOn ":\n" | none
    guard (heading == name || heading == "(anonymous namespace)::" ++ name)
    let body := (String.intercalate ":\n" rest).trimAscii.toString
    guard (body.endsWith "}")
    return body
  let [body] := bodies | throw <| IO.userError s!"expected one C++ definition of {name}"
  return body

elab "fourHCpp!" name:str : term => do
  return Lean.mkStrLit (← cppDeclaration name.getString (← Lean.getFileName))

abbrev Memory := Nat → UInt8

/-- Observable effect of libc memcpy on nonoverlapping, backed ranges. -/
def copyBytes (m : Memory) (src dst n : Nat) : Memory := fun i =>
  if dst ≤ i ∧ i < dst + n then m (src + (i - dst)) else m i

/-- Pointer expressions supported in the two calls to memcpy. -/
inductive Address where
  | prefix | cursor | behind
deriving DecidableEq

private def Address.cpp : Address → String
  | .prefix => "output + pos"
  | .cursor => "output + pos + copied"
  | .behind => "output + pos - distance"

private def Address.atPos (pos distance copied : Nat) : Address → Nat
  | .prefix => pos
  | .cursor => pos + copied
  | .behind => pos - distance

structure CopyCall where
  dst : Address
  src : Address
deriving DecidableEq

private def CopyCall.run (call : CopyCall) (m : Memory) (pos distance copied count : Nat) :=
  copyBytes m (call.src.atPos pos distance copied) (call.dst.atPos pos distance copied) count

private def CopyCall.cpp (call : CopyCall) (count : String) :=
  "std::memcpy(" ++ call.dst.cpp ++ ", " ++ call.src.cpp ++ ", " ++ count ++ ");"

structure Schedule where
  seed : CopyCall
  step : CopyCall
deriving DecidableEq

private def Schedule.cpp (k : Schedule) := "void copy_match(uint8_t *output, size_t pos, unsigned int length, unsigned int distance) {\n    unsigned int copied = std::min(length, distance);\n    " ++ k.seed.cpp "copied" ++ "\n    while (copied < length)\n        {\n            const unsigned int next = std::min(copied, length - copied);\n            " ++ k.step.cpp "next" ++ "\n            copied += next;\n        }\n}"

private def grow (call : CopyCall) (pos distance : Nat) (m : Memory) (copied left : Nat) : Memory :=
  if _h : copied > 0 ∧ left > 0 then
    let n := min copied left
    grow call pos distance (call.run m pos distance copied n) (copied + n) (left - n)
  else m
termination_by left
decreasing_by omega

def Schedule.run (k : Schedule) (m : Memory) (pos distance length : Nat) : Memory :=
  let seed := min length distance
  grow k.step pos distance (k.seed.run m pos distance seed seed) seed (length - seed)

def nativeSchedule : Schedule := ⟨⟨.prefix, .behind⟩, ⟨.cursor, .prefix⟩⟩

set_option maxRecDepth 4096 in
/-- Both the operational interpreter and the checked Clang spelling use
the addresses in the same tree. All other loop operations are fixed
by the grammar above. -/
theorem copy_source : fourHCpp! "copy_match" = nativeSchedule.cpp := rfl

/-- A match at pos repeats the last distance bytes of the initialized prefix. -/
private def filled (m : Memory) (pos distance n : Nat) : Memory := fun i =>
  if pos ≤ i ∧ i < pos+n then m (pos-distance + (i-pos)%distance) else m i

private theorem first_copy (m : Memory) {pos d n : Nat} (short : n ≤ d) :
    copyBytes m (pos-d) pos n = filled m pos d n := by
  funext i
  simp only [copyBytes, filled]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt (by omega : i-pos < d)]
  · rfl

private theorem next_copy (m : Memory) {pos d k n : Nat}
    (period : d ∣ k) (short : n ≤ k) :
    copyBytes (filled m pos d k) pos (pos+k) n = filled m pos d (k+n) := by
  funext i
  simp only [copyBytes, filled]
  by_cases inPiece : pos+k ≤ i ∧ i < pos+k+n
  · have before : pos ≤ pos + (i-(pos+k)) ∧ pos+(i-(pos+k)) < pos+k := by omega
    have after : pos ≤ i ∧ i < pos+(k+n) := by omega
    rw [if_pos inPiece, if_pos before, if_pos after]
    have addBack : i-pos = (i-(pos+k)) + k := by omega
    rw [addBack, Nat.add_mod, Nat.mod_eq_zero_of_dvd period]
    simp
  · rw [if_neg inPiece]
    by_cases old : pos ≤ i ∧ i < pos+k
    · rw [if_pos old, if_pos (by omega)]
    · rw [if_neg old, if_neg (by omega)]

private theorem grow_eq (m : Memory) {pos d k left : Nat} (positive : 0 < k)
    (period : left > 0 → d ∣ k) :
    grow ⟨.cursor, .prefix⟩ pos d (filled m pos d k) k left = filled m pos d (k+left) := by
  rw [grow]
  split
  · rename_i active
    let n := min k left
    have hsmall : n ≤ k := Nat.min_le_left _ _
    have hleft : n ≤ left := Nat.min_le_right _ _
    have hn : 0 < n := by dsimp [n]; omega
    have hdiv := period active.2
    change grow _ _ _ (copyBytes _ pos (pos+k) n) (k+n) (left-n) = _
    rw [next_copy m hdiv hsmall]
    have more : left-n > 0 → d ∣ k+n := by
      intro rest
      have eq : n = k := by dsimp [n] at *; omega
      rw [eq]
      exact Nat.dvd_add hdiv hdiv
    rw [grow_eq m (by omega) more, show k+n+(left-n) = k+left by omega]
  · rename_i idle
    simp [show left = 0 by omega]
termination_by left
decreasing_by omega

theorem copy_effect (m : Memory) (pos d n : Nat) (positive : 0 < d) :
    nativeSchedule.run m pos d n = filled m pos d n := by
  simp only [nativeSchedule, Schedule.run, CopyCall.run, Address.atPos]
  rw [first_copy m (Nat.min_le_right n d)]
  by_cases empty : n = 0
  · subst n
    rw [grow]; simp
  · have seed : 0 < min n d := by omega
    have multiple : n - min n d > 0 → d ∣ min n d := by
      intro more
      rw [Nat.min_eq_right (by omega : d ≤ n)]
      exact Nat.dvd_refl _
    rw [grow_eq m seed multiple, show min n d + (n-min n d) = n by omega]

/-- Memory safety also holds for the shortest possible distance, one. The
seed and each subsequent doubling copy read exclusively initialized bytes. -/
theorem seed_disjoint {pos d n cap : Nat} (history : d ≤ pos) (room : pos+n ≤ cap) :
    pos-d + min n d ≤ pos ∧ pos+min n d ≤ cap := by omega

theorem next_disjoint {pos k n cap : Nat} (within : k ≤ n) (room : pos+n ≤ cap) :
    pos + min k (n-k) ≤ pos+k ∧ pos+k + min k (n-k) ≤ cap := by omega

/-- Newest byte first, as in the independent overlapping-copy definition. -/
def history (m : Memory) : Nat → List UInt8
  | 0 => []
  | n+1 => m n :: history m n

private theorem history_index (m : Memory) {p i : Nat} (bound : i < p) :
    (history m p)[i]? = some (m (p-1-i)) := by
  induction p generalizing i with
  | zero => omega
  | succ p ih =>
    cases i with
    | zero => simp [history]
    | succ i =>
      simp only [history, List.getElem?_cons_succ, Nat.add_sub_cancel]
      rw [ih (by omega)]
      congr 2
      omega

private theorem history_agree {a b : Memory} (p : Nat) (agree : ∀ i < p, a i = b i) :
    history a p = history b p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp [history, agree p (by omega), ih (fun i hi => agree i (by omega))]

private theorem copy_from_history (m : Memory) (p d n : Nat) (positive : 0 < d) (backed : d ≤ p)
    (steps : ∀ j < n, m (p+j-d) = m (p+j)) :
    LZ4Block.copyMatch d n (history m p) = some (history m (p+n)) := by
  induction n generalizing p with
  | zero => simp [LZ4Block.copyMatch]
  | succ n ih =>
    have head := steps 0 (by omega)
    simp only [Nat.add_zero] at head
    simp only [LZ4Block.copyMatch, history_index m (show d-1 < p by omega),
      show p-1-(d-1) = p-d by omega, head]
    change LZ4Block.copyMatch d n (history m (p+1)) = _
    rw [ih (p+1) (by omega)]
    · congr 2; omega
    · intro j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using steps (j+1) (by omega)

/-- For every starting buffer, valid distance and match length, the bytes
produced by the native memcpy loop equal the byte-at-a-time 4h history. -/
theorem copyMatch_eq (m : Memory) {p d n : Nat} (positive : 0 < d) (backed : d ≤ p) :
    LZ4Block.copyMatch d n (history m p) =
      some (history (nativeSchedule.run m p d n) (p+n)) := by
  rw [copy_effect _ _ _ _ positive]
  let a := filled m p d n
  have past : history m p = history a p := history_agree _ (by
    intro i hi; simp [a, filled, show ¬p ≤ i by omega])
  rw [past]
  apply copy_from_history _ _ _ _ positive backed
  intro j hj
  have inside : p ≤ p+j ∧ p+j < p+n := by omega
  simp only [a, filled, if_pos inside, Nat.add_sub_cancel_left]
  by_cases shorter : j < d
  · rw [if_neg (by omega), Nat.mod_eq_of_lt shorter, show p+j-d = p-d+j by omega]
  · rw [if_pos (by omega), show p+j-d-p = j-d by omega]
    have split : j = (j-d)+d := by omega
    have reduced : j % d = (j-d) % d := calc
      _ = ((j-d)+d)%d := congrArg (· % d) split
      _ = _ := Nat.add_mod_right _ _
    rw [reduced]
end RegScript.FourHNative
