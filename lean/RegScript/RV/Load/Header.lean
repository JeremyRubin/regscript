import RegScript.RV.Load.Entry

namespace RegScript.RVReadLiterals
open RV64

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def spills : List (Nat × Nat) :=
  [(1,632), (8,624), (9,616), (18,608), (19,600), (20,592),
   (21,584), (22,576), (23,568), (24,560), (25,552), (26,544)]

private theorem prologue (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+13) 2 r =
      let f := a.plus (r 2) (2^64-640)
      Spill.save a r f (execute a code k 15 (put r 2 f)) spills := by rfl

def prepared (r : Registers) (src byte kind format : Nat) :=
  put (put (put (put (put (put r 16 src) 14 byte) 5 1) 8 (rv.left byte 60)) 15 kind) 8 format

private theorem header (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+8) 15 r =
      .read 8 (a.plus (r 11) 0) fun src =>
      .read 1 (a.plus src 0) fun byte =>
        let kind := a.mask byte 3
        let format := a.right (a.left byte 60) 62
        let one := a.plus 0 1
        let t := put (put (put (put (put (put r 16 src) 14 byte) 5 one) 8 (a.left byte 60)) 15 kind) 8 format
        .write 4 (a.plus (r 13) 8) (a.low kind)
          (if one < kind then execute a code k 39 t else execute a code k 23 t) := by rfl

/-- Nonempty input saves the frame and reads exactly one header byte
before choosing the flat or Huffman path. -/
theorem drive_header {r : Registers} {m : RAM} {f n src : Nat} (k : Nat)
    (room : f+640 < 2^64) (stack : r 2 = f+640)
    (record : r 11+16 ≤ 2^64) (lit : r 13+12 ≤ 2^64)
    (length : readLE m 8 (r 11+8) = n) (positive : 0 < n)
    (pointer : readLE m 8 (r 11) = src)
    (stable : r 11+16 ≤ f ∨ f+640 ≤ r 11)
    (backed : src < f ∨ f+640 ≤ src) :
    let byte := (m src).toNat
    let kind := byte%4
    let format := byte/4%4
    let saved := applyStores (Spill.saves r f spills) m
    let t := prepared (put (put r 17 n) 2 f) src byte kind format
    (linked readLiteralsBytes (k+23) r).drive m =
      (execute rv code k (if 1 < kind then 39 else 23) t).drive
        (storeLE saved 4 (r 13+8) kind) := by
  intro byte kind format saved t
  have same (p : Nat) (away : p < f ∨ f+640 ≤ p) : saved p = m p := by
    apply Spill.untouched_byte (fields := spills)
    intro x hx
    have bound : ∀ x ∈ spills, x.2+8 ≤ 640 := by decide +kernel
    have := bound x hx
    omega
  have ptr : readLE saved 8 (r 11) = src :=
    (read_same _ _ fun p _ _ => same p (by omega)).trans pointer
  have data : readLE saved 1 src = byte := by simp [readLE, same src backed, byte]
  have alloc : rv.plus (r 2) (2^64-640) = f := by change (_ + _) % 2^64 = _; omega
  have save (next : Trace) :
      (Spill.save rv (put r 17 n) f next spills).drive m = next.drive saved := by
    have plus (i : Nat) (hi : i ≤ 632) : rv.plus f i = f+i :=
      Nat.mod_eq_of_lt (by omega : f+i < 2^64)
    simp (disch := decide) only [Spill.save, spills, Trace.drive, saved, Spill.saves,
      List.map_cons, List.map_nil, applyStores, plus]
    rfl
  have shift : rv.right (rv.left byte 60) 62 = format := by
    change slli byte 60 >>> 62 = byte/4%4
    rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have addr : src < 2^64 := pointer ▸ read_fits m 8 (r 11)
  have mask : rv.mask byte 3 = kind := Nat.and_two_pow_sub_one_eq_mod _ 2
  have low : rv.low kind = kind := Nat.mod_eq_of_lt (by unfold kind; omega : kind < 2^32)
  change (execute rv code (k+8+13+2) 0 r).drive _ = _
  rw [entry, show rv.plus (r 11) 8 = r 11+8 from Nat.mod_eq_of_lt (by omega), Trace.drive, length]
  rw [if_neg (Nat.ne_of_gt positive), prologue]
  rw [show put r 17 n 2 = r 2 from rfl, alloc, save, header]
  change (Trace.read 8 (rv.plus (r 11) 0) _).drive saved = _
  rw [show rv.plus (r 11) 0 = r 11 from Nat.mod_eq_of_lt (by omega), Trace.drive, ptr]
  rw [show rv.plus src 0 = src from Nat.mod_eq_of_lt addr, Trace.drive, data]
  dsimp only
  rw [mask, shift, low, Trace.drive]
  rw [show rv.plus (put (put r 17 n) 2 f 13) 8 = r 13+8 from Nat.mod_eq_of_lt (by omega : r 13+8 < 2^64)]
  rw [show rv.plus 0 1 = 1 from rfl]
  split <;> rfl

end RegScript.RVReadLiterals
