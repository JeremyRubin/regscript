import RegScript.NativeReceipt
import RegScript.CRead
import RegScript.ScanPrefix

namespace RegScript.Native.ReadSequence
open Wire VM

structure Read where
  dst : Register
  count : UInt8

private def header (r : Read) : UInt8 := UInt8.ofNat r.dst.val

def wire : List Read → Bytes
  | [] => []
  | r :: rs => header r :: r.count :: wire rs

private def code (offset : Nat) : List Read → List Instr
  | [] => []
  | r :: rs => .op offset (header r) [r.count] :: code (offset + 2) rs

private theorem header_nat (r : Read) : (header r).toNat = r.dst.val :=
  UInt8.toNat_ofNat_of_lt' (by change r.dst.val < 256; have := r.dst.isLt; omega)

private theorem scan_range (rs : List Read) (fuel off : Nat) (enough : rs.length ≤ fuel) :
    scanRange fuel off 0 0 (wire rs) [] = .program (code off rs) := by
  induction rs generalizing off fuel with
  | nil => cases fuel <;> rfl
  | cons r rs ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have family : (header r).toNat / 16 = 0 := by rw [header_nat]; have := r.dst.isLt; omega
      have head : frame (header r) (r.count :: wire rs) = some (.op [r.count] (wire rs)) := by
        simp [frame, family, fixed, span]
      simp only [wire, code, scanRange, head]
      apply (scanRange_cons_program_iff ..).2
      exact ⟨_, ih fuel (off + 2) (by simpa using enough), rfl⟩

private theorem wire_length (rs : List Read) : rs.length ≤ (wire rs).length := by
  induction rs <;> simp_all [wire] <;> omega

private theorem parse (rs : List Read) : scan (wire rs) = .program (code 0 rs) := by
  exact scan_range _ _ _ (wire_length _)

def byteCount : List Read → Nat
  | [] => 0
  | r :: rs => r.count.toNat + byteCount rs

private theorem exec_read (ctx : Context) (f : ExecFrame) (off : Nat) (r : Read) (s : Machine) :
    execInstr ctx f (.op off (header r) [r.count]) s =
      if 1 ≤ s.work ∧ r.count ≠ 0 ∧ r.count.toNat ≤ s.stream.length then some {s with
        work := s.work - 1, stream := s.stream.drop r.count.toNat,
        registers := fun i => if i.val = r.dst.val then s.stream.take r.count.toNat else s.registers i}
      else none := by
  have family : r.dst.val / 16 = 0 := by have := r.dst.isLt; omega
  have dst : r.dst.val % 16 = r.dst.val := Nat.mod_eq_of_lt (by have := r.dst.isLt; omega)
  have width : r.count.toNat ≤ 520 := by have := r.count.toNat_lt; omega
  by_cases w : 1 ≤ s.work <;> by_cases n : r.count = 0 <;> by_cases k : r.count.toNat ≤ s.stream.length <;>
    simp [execInstr, base, header_nat, family, dst, Machine.debit, Machine.read, Machine.write,
      guard, w, n, k, r.dst.isLt, width, failure]

/-- An induction at any machine and instruction offset. Each successful READ
writes only a named register, consumes its count, and pays one dispatch unit. -/
private theorem run_iff (rs : List Read) (ctx : Context) (f : ExecFrame) (off : Nat)
    (s : Machine) (remaining : Nat) :
    (execCode ctx f (code off rs) s).bind finish = some (.normal remaining) ↔
      rs.all (fun r => r.count != 0) ∧ s.stream.length = byteCount rs ∧
      s.stack = [] ∧ s.alt = [] ∧ s.work = remaining + rs.length := by
  induction rs generalizing s off with
  | nil =>
    simp [code, execCode, finish, byteCount, and_assoc]
  | cons r rs ih =>
    simp only [code, execCode, exec_read, Option.bind_assoc]
    by_cases fits : 1 ≤ s.work ∧ r.count ≠ 0 ∧ r.count.toNat ≤ s.stream.length
    · rw [if_pos fits, Option.bind_some]
      rw [ih]
      simp [byteCount, fits.2.1]
      grind
    · rw [if_neg fits]
      simp [byteCount]
      grind

/-- Any number of raw READ instructions, any named destinations and count
bytes, every stream and starting budget. Extra bytes at exit reject. -/
theorem eval_eq (rs : List Read) (ctx : Context) (stream : Bytes) (budget : Nat) :
    evalLeaf ctx (wire rs) stream budget =
      if rs.all (fun r => r.count != 0) ∧ stream.length = byteCount rs ∧ rs.length ≤ budget
      then some (.normal (budget - rs.length)) else none := by
  simp only [evalLeaf, parse]
  by_cases ok : rs.all (fun r => r.count != 0) ∧ stream.length = byteCount rs ∧ rs.length ≤ budget
  · rw [if_pos ok, run_iff]
    exact ⟨ok.1, ok.2.1, rfl, rfl, by dsimp; omega⟩
  · rw [if_neg ok]
    cases run : (execCode ctx (.start (wire rs) (code 0 rs)) (code 0 rs)
        { stream, work := budget }).bind finish with
    | none => rfl
    | some result =>
      cases result with
      | normal remaining =>
        obtain ⟨pos, len, _, _, balance⟩ := (run_iff ..).mp run
        exact False.elim (ok ⟨pos, len, by dsimp at balance; omega⟩)
      | marker =>
        have bad := evalLeaf_ne_marker_of_program ctx stream budget (parse rs)
        simp only [evalLeaf, parse] at bad
        contradiction

/-- The receipt-relevant state of a source READ step consists of its unread
byte count and remaining work. The native one-step check uses the same
exported readFits predicate for every cursor and named-register destination. -/
def remaining : List Read → UInt64 → UInt32 → Option Nat
  | [], left, work => if left == 0 then some work.toNat else none
  | r :: rs, left, work =>
    if readFits work left r.count then remaining rs (left - r.count.toUInt64) (work - 1) else none

private theorem remaining_iff (rs : List Read) (left : UInt64) (work : UInt32) (out : Nat) :
    remaining rs left work = some out ↔
      rs.all (fun r => r.count != 0) ∧ left.toNat = byteCount rs ∧ work.toNat = out + rs.length := by
  induction rs generalizing left work with
  | nil =>
    have eqzero : left.toNat = 0 ↔ left = 0 := UInt64.toNat_inj (a := left) (b := 0)
    by_cases zero : left = 0 <;> simp [remaining, byteCount, zero, eqzero]
  | cons r rs ih =>
    have fits : readFits work left r.count ↔
        work.toNat ≥ 1 ∧ r.count ≠ 0 ∧ r.count.toNat ≤ left.toNat := by
      have eqzero : work.toNat = 0 ↔ work = 0 := UInt32.toNat_inj (a := work) (b := 0)
      simp [readFits, UInt64.le_iff_toNat_le]
      grind
    rw [remaining]
    by_cases good : readFits work left r.count
    · rw [if_pos good, ih]
      have ⟨w, n, span⟩ := fits.mp good
      have cost : (1 : UInt32) ≤ work := UInt32.le_iff_toNat_le.mpr w
      have bits : r.count.toUInt64 ≤ left := UInt64.le_iff_toNat_le.mpr span
      simp [byteCount, n, UInt32.toNat_sub_of_le _ _ cost, UInt64.toNat_sub_of_le _ _ bits]
      grind
    · rw [if_neg good]
      simp [byteCount]
      exact fun n _ len balance => good (fits.mpr ⟨by omega, n, by omega⟩)

/-- Composing the native receipt transition for any number of reads agrees
with execution of the corresponding bytes, for every representable balance. -/
theorem remaining_eq_leaf (rs : List Read) (ctx : Context) (stream : Bytes) (left : UInt64)
    (work : UInt32) (length : left.toNat = stream.length) :
    (remaining rs left work).map Result.normal = evalLeaf ctx (wire rs) stream work.toNat := by
  rw [eval_eq]
  split
  · rename_i ok
    have run := (remaining_iff rs left work (work.toNat - rs.length)).mpr
      ⟨ok.1, length.trans ok.2.1, by omega⟩
    simp [run]
  · rename_i bad
    cases run : remaining rs left work with
    | none => rfl
    | some out =>
      have ⟨pos, len, bal⟩ := (remaining_iff rs left work out).mp run
      exact False.elim (bad ⟨pos, length.symm.trans len, by omega⟩)

/-- For every authenticated positive-depth path, the serialized program
alone funds every READ dispatch. The witness must have exactly the requested
total length, including on the empty script. -/
theorem checkInput_eq (rs : List Read) (tx : Host.Tx) (idx : UInt32) (input : Host.Input)
    (stream path : Bytes) (payload : Option Bytes)
    (hi : tx.inputs[idx.toNat]? = some input)
    (depth : path ≠ [] ∧ path.length % 32 = 0 ∧ path.length ≤ 4096)
    (commitment : input.spent.script = [0x52, 0x20] ++ Host.merkleRoot Hash.sha256 path
      (Host.leafHash Hash.sha256 (wire rs))) :
    let witness := Host.leafWitness (wire rs) stream path payload
    let size := Host.witnessSize witness
    Host.checkInput tx idx witness =
      if size ≤ 4000000 ∧ rs.all (fun r => r.count != 0) ∧ stream.length = byteCount rs
      then some (.register (.normal (571 + size - rs.length))) else none := by
  dsimp only
  rw [Host.checkInput_eq_leaf tx idx input _ _ _ _ hi depth commitment]
  let size := Host.witnessSize (Host.leafWitness (wire rs) stream path payload)
  have code_size := wire_length rs
  have funded : rs.length ≤ 571 + size := by
    simp only [size, Host.leafWitness, Host.witnessSize, List.cons_append, List.map_cons,
      List.sum_cons]
    omega
  by_cases cap : size ≤ 4000000
  · rw [if_pos cap, eval_eq]
    by_cases good : rs.all (fun r => r.count != 0) ∧ stream.length = byteCount rs
    · rw [if_pos ⟨good.1, good.2, funded⟩, if_pos ⟨cap, good⟩]
      rfl
    · rw [if_neg (fun h => good ⟨h.1, h.2.1⟩), if_neg (fun h => good h.2)]
      rfl
  · rw [if_neg cap, if_neg (fun h => cap h.1)]

end RegScript.Native.ReadSequence
