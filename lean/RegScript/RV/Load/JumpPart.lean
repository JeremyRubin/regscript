import RegScript.RV.Load.JumpInput

namespace RegScript.RVReadLiterals.Jump
open RV64 Zstd
open RVCopyLiterals (PlainAt)

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

/-- Each unrolled jump advances by the size from its own pair of
header bytes. The stored cursor is backed by exactly that slice. -/
theorem drive_part (i : Jump) {s : Registers} {lit src off : Nat} {m : RAM} (k : Nat)
    (input : ByteArray) (record : i.record s = lit) (base : s 14 = src)
    (size : i.available rv s = input.size-off) (ptr : i.pointer rv s = src+off)
    (room : lit+92 ≤ 2^64) (range : 6 ≤ off ∧ off ≤ input.size)
    (fits : src+input.size < 2^64) (small : input.size ≤ 4000000)
    (separate : src+input.size ≤ lit ∨ lit+92 ≤ src)
    (data : PlainAt m src input 0 input.size) :
    let run := (execute rv code (k+31+i.cost) i.entry s).drive m
    match i.readPart input off with
    | none => Rejected s m k run
    | some (part, bits) => i.Installed s m k lit src (src+off) (input.size-off) run part bits := by
  intro run
  have jump := i.offset_bound
  have field := i.field_bound
  let n := little input i.offset 2
  let y := readLE m 1 (src+(i.offset+1))
  let x := readLE m 1 (src+i.offset)
  let u := i.checked rv s y x n
  have kept : Kept s u := i.kept_checked s y x n
  have step := i.read_step rv s (k+31)
  rw [base, size, ptr, record,
    show rv.plus src i.offset = src+i.offset from Nat.mod_eq_of_lt (by omega),
    show rv.plus src (i.offset+1) = src+(i.offset+1) from Nat.mod_eq_of_lt (by omega),
    show rv.plus lit i.field = lit+i.field from Nat.mod_eq_of_lt (by omega)] at step
  have word : rv.join (rv.left y 8) x = n := jump_word data (by omega)
  have route := congrArg (fun tr : Trace => tr.drive m) step
  dsimp only at route
  rw [Trace.drive, Trace.drive] at route
  unfold x y at word
  rw [word] at route
  change run = _ at route
  have parse : i.readPart input off = (do
      let part ← slice input off n
      return (part, ← startBits part)) := by
    simp [readPart, le, show i.offset+2 ≤ input.size by omega, guard, n]
  rw [parse]
  by_cases short : input.size-off < n
  · have absent : slice input off n = none := by
      simp [slice, guard, failure, show ¬off+n ≤ input.size by omega]
    rw [if_pos short] at route
    rw [absent]
    exact ⟨k+31+(i.cost-i.checkCost)+1, u, by omega, route, kept⟩
  have bound : off+n ≤ input.size := by omega
  let part := input.extract off (off+n)
  have present : slice input off n = some part := by simp [slice, guard, bound, part]
  rw [present]
  rw [if_neg short] at route
  by_cases empty : n = 0
  · have none : startBits part = none := by
      have h : part.size = 0 := by simp [part, empty]
      have absent : part[part.size-1]? = none := getElem?_neg _ _ (by omega)
      simp [startBits, absent]
    rw [if_pos empty] at route
    simp only [bind, Option.bind, none]
    exact ⟨k+31+(i.cost-i.checkCost), u, by omega, route, kept⟩
  let addr := src+off+(n-1)
  let z := readLE m 1 addr
  let v := i.probed u (src+off) (n-1) addr z
  have dec : rv.plus n (2^64-1) = n-1 := by
    change (n+(2^64-1))%2^64 = n-1
    omega
  rw [if_neg empty, dec, show rv.plus (src+off) (n-1) = addr from Nat.mod_eq_of_lt (by omega),
    show rv.plus addr 0 = addr from Nat.mod_eq_of_lt (by unfold addr; omega),
    Trace.drive] at route
  obtain ⟨len, byte, marker⟩ := valid_marker data bound empty
  change part.size = n at len
  change z < 256 at byte
  change startBits part = if z = 0 then none else some (8*(n-1)+z.log2) at marker
  simp only [bind, Option.bind, marker]
  by_cases zero : z = 0
  · rw [if_pos zero]
    rw [if_pos zero] at route
    exact ⟨k+31+i.afterProbe, v, by omega, route, kept.trans (i.kept_probed _ _ _ _ _)⟩
  rw [if_neg zero]
  let written := storeLE m 8 (lit+i.field) (src+off)
  have reload : readLE written 1 addr = z := by
    apply read_same
    intro p lo hi
    unfold addr at lo hi
    exact store_outside _ _ _ _ _ (by omega)
  have subtract : rv.minus (input.size-off) n = input.size-off-n := by
    change ((input.size-off)+2^64-n)%2^64 = _
    omega
  have scale : rv.left (n-1) 3 = 8*(n-1) := by
    change ((n-1) <<< 3)%2^64 = _
    rw [Nat.shiftLeft_eq]; omega
  unfold written at reload
  rw [if_neg zero, Trace.drive, Trace.drive, reload, subtract, scale] at route
  obtain ⟨j, t, budget, save, stable, total, segment, next⟩ :=
    i.drive_scan k written y x (src+off) n z (input.size-off) lit src
      record base size (by omega) byte room (by omega)
  refine ⟨j, t, budget, route.trans save, stable, total, segment, ?_⟩
  rw [len]
  exact next

end RegScript.RVReadLiterals.Jump
