import RegScript.RV.Load.Marker
import RegScript.RV.Copy.Source

namespace RegScript.RVReadLiterals
open RV64 Zstd
open RVCopyLiterals (PlainAt)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

private theorem nonempty (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 189 s =
      if s 20 = 0 then execute a code k 127 s else execute a code k 190 s := by rfl

private def probed (s : Registers) (off last x : Nat) :=
  put (put (put s 10 off) 11 last) 12 x

private theorem probe (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 190 s =
      let off := a.plus (s 20) (2^64-1)
      let last := a.plus (s 14) off
      .read 1 (a.plus last 0) fun x =>
        let t := probed s off last x
        if x = 0 then execute a code k 127 t else execute a code k 194 t := by rfl

private def ready (a : Alu) (s : Registers) (x bits : Nat) :=
  put (put (put s 11 x) 12 (a.plus 0 2)) 10 bits

private theorem install (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 194 s =
      (.write 8 (a.plus (s 13) 16) (s 14) <|
      .read 1 (a.plus (s 11) 0) fun x =>
        execute a code k 198 (ready a s x (a.left (s 10) 3))) := by rfl

def startMemory (m : RAM) (lit src : Nat) : Option Nat → RAM
  | none => m
  | some bits => storeLE (storeLE m 8 (lit+16) src) 4 (lit+24) bits

theorem last_read {m : RAM} {src : Nat} {input : ByteArray}
    (data : PlainAt m src input 0 input.size) (i : Nat) (lt : i < input.size) :
    readLE m 1 (src+i) = input[i].toNat := by
  have eq := data.2 i lt
  rw [Nat.zero_add, getElem?_pos input i lt] at eq
  simp [readLE, Option.some.inj eq]

/-- The inline initializer reads the last byte twice on success. The
pointer store between those reads must leave the marker unchanged. -/
theorem drive_start {s : Registers} {src lit : Nat} {m : RAM} (k : Nat) (input : ByteArray)
    (record : s 13 = lit) (source : s 14 = src) (length : s 20 = input.size)
    (room : lit+92 ≤ 2^64) (fits : src+input.size ≤ 2^64) (small : input.size ≤ 4000000)
    (separate : src+input.size ≤ lit ∨ lit+92 ≤ src)
    (data : PlainAt m src input 0 input.size) :
    let result := startBits input
    ∃ j t, k ≤ j ∧ (execute rv code (k+42) 189 s).drive m =
      (execute rv code j 128 t).drive (startMemory m lit src result) ∧
      t 10 = (if result.isSome then 1 else 0) ∧ t 2 = s 2 ∧ ∀ i, fixed i → t i = s i := by
  intro result
  have first := nonempty rv s (k+41)
  rw [length] at first
  by_cases empty : input.size = 0
  · have failed : result = none := by
      have absent : input[input.size-1]? = none := getElem?_neg _ _ (by omega)
      simp [result, startBits, absent]
    refine ⟨k+40, put s 10 (rv.plus 0 0), by omega, ?_, by rw [failed]; rfl, rfl, ?_⟩
    · rw [first, if_pos empty, reject_step rv s (k+40), failed, startMemory]
    intro i hi
    exact if_neg (by unfold fixed at hi; omega)
  let off := input.size-1
  have lt : off < input.size := by unfold off; omega
  let x := input[off]
  have present : input[input.size-1]? = some x := getElem?_pos input off lt
  have addr : rv.plus (src+off) 0 = src+off := Nat.mod_eq_of_lt (by omega)
  have dec : rv.plus input.size (2^64-1) = off := by
    change (input.size+(2^64-1))%2^64 = input.size-1
    omega
  let u := probed s off (src+off) x.toNat
  have checked : (execute rv code (k+42) 189 s).drive m =
      (execute rv code (k+37) (if x.toNat = 0 then 127 else 194) u).drive m := by
    rw [first, if_neg empty, probe rv s (k+37), length, source, dec]
    dsimp only
    rw [show rv.plus src off = src+off from Nat.mod_eq_of_lt (by omega), addr, Trace.drive,
      last_read data off lt]
    by_cases zero : x.toNat = 0
    · rw [if_pos zero, if_pos zero]
    · rw [if_neg zero, if_neg zero]
  have kept (i : Nat) (hi : fixed i) : u i = s i := by
    unfold fixed at hi
    simp only [u, probed, put, if_neg (show i ≠ 10 by omega), if_neg (show i ≠ 11 by omega),
      if_neg (show i ≠ 12 by omega)]
  by_cases zero : x = 0
  · have failed : result = none := by simp [result, startBits, present, zero, guard, failure]
    refine ⟨k+36, put u 10 (rv.plus 0 0), by omega, ?_, by rw [failed]; rfl, rfl, ?_⟩
    · rw [checked, if_pos (show x.toNat = 0 by rw [zero]; rfl),
        reject_step rv u (k+36), failed, startMemory]
    intro i hi
    exact (if_neg (by unfold fixed at hi; omega : i ≠ 10)).trans (kept i hi)
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero (fun h => zero (UInt8.toNat_inj.mp h))
  have ok : result = some (8*off+x.toNat.log2) := by
    simp [result, startBits, present, zero, guard, off]
  let written := storeLE m 8 (lit+16) src
  have reload : readLE written 1 (src+off) = x.toNat := by
    refine Eq.trans (read_same _ _ ?_) (last_read data off lt)
    intro p lo hi
    exact store_outside _ _ _ _ _ (by omega)
  let v := ready rv u x.toNat (8*off)
  have placed : (execute rv code (k+37) 194 u).drive m =
      (execute rv code (k+33) 198 v).drive written := by
    rw [install rv u (k+33), show u 13 = lit from record, show u 14 = src from source,
      show u 11 = src+off from rfl, show u 10 = off from rfl,
      show rv.plus lit 16 = lit+16 from Nat.mod_eq_of_lt (by omega), addr,
      show rv.left off 3 = 8*off by
        change (off <<< 3)%2^64 = _
        rw [Nat.shiftLeft_eq]; omega,
      Trace.drive, Trace.drive]
    unfold written at reload
    rw [reload]
  obtain ⟨j, t, time, step, value, stack, same⟩ :=
    drive_marker (s := v) (off := off) (x := x.toNat) k written rfl rfl rfl record
      pos x.toNat_lt (by omega) room
  refine ⟨j, t, time, ?_, by rw [ok]; exact value, stack, ?_⟩
  · rw [checked, if_neg (Nat.ne_of_gt pos), placed, step, ok, startMemory]
  intro i hi
  rw [same i hi, ← kept i hi]
  unfold fixed at hi
  simp only [v, ready, put, if_neg (show i ≠ 10 by omega), if_neg (show i ≠ 11 by omega),
    if_neg (show i ≠ 12 by omega)]

end RegScript.RVReadLiterals
