import RegScript.RV.Reserve.Reader
import RegScript.RVReader

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def savedArgs (s : Registers) :=
  put (put (put s 23 (s 12)) 24 (s 10)) 25 (s 13)

private def args (s : Registers) (f : Nat) :=
  put (put (put (put (savedArgs s) 10 (f+8)) 11 (f+39)) 1 (address 61)) 1 (address 63)

private theorem byteAt : embedded (load rsByteBytes 0) code 116 = true := by decide +kernel

private theorem invoke (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+10) 53 s =
      (.write 8 (a.plus (s 2) 8) (s 11) <|
      .write 8 (a.plus (s 2) 16) (s 14) <|
      .write 8 (a.plus (s 2) 24) 0 <|
      let u := put (put (put s 23 (a.plus (s 12) 0)) 24 (a.plus (s 10) 0)) 25 (a.plus (s 13) 0)
      let t := put (put u 10 (a.plus (s 2) 8)) 11 (a.plus (s 2) 39)
      dispatch code.length (jalrTarget (address 61) 220) (put (put t 1 (address 61)) 1 (address 63))
        (execute a code k)) := by rfl

structure Backed (m : RAM) (f src : Nat) (wire : List Byte) : Prop where
  endPtr : src+wire.length ≤ 2^64
  away : src+wire.length ≤ f ∨ f+128 ≤ src
  bytes : ∀ i b, wire[i]? = some b → readLE m 1 (src+i) = b.val

/-- The compiler spills the input count and output pointers into saved
registers. It uses the first 40 bytes of the stack frame for the reader
and its two destinations. -/
theorem drive_lead {s : Registers} {f src : Nat} {m : RAM} {wire : List Byte} (k : Nat)
    (room : f+128 < 2^64) (sp : s 2 = f) (ptr : s 11 = src) (size : s 14 = wire.length)
    (fits : ∀ i, i = 10 ∨ i = 12 ∨ i = 13 → s i < 2^64)
    (safe : src < 2^64) (len : wire.length < 2^64) (data : Backed m f src wire) :
    ∃ j t after, k ≤ j ∧ (execute rv code (k+22) 53 s).drive m =
        (execute rv code j 63 t).drive after ∧
      Restores (savedArgs s) t ∧ Scratch f m after ∧
      t 10 = (if wire.isEmpty then 0 else 1) ∧
      ∀ b tail, wire = b :: tail → readLE after 1 (f+39) = b.val ∧ Reader after f src 1 tail := by
  let init := storeLE (storeLE (storeLE m 8 (f+8) src) 8 (f+16) wire.length) 8 (f+24) 0
  let bytes := wire.map (fun b => b.val.toUInt8)
  let es := RVReader.byteEvents (f+8) (f+39) src 0 bytes
  let after := applyStores es init
  have setup : Scratch f m init := by
    intro p hp
    unfold init
    repeat' rw [store_outside _ _ _ _ _ (by omega)]
  have base : readLE init 8 (f+8) = src := by
    unfold init
    rw [read_away _ _ _ _ _ _ (by omega), read_away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ safe
  have length : readLE init 8 (f+16) = wire.length := by
    unfold init
    rw [read_away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ len
  have zero : readLE init 8 (f+24) = 0 := read_store _ _ _ _ (by decide)
  have eq : bytes.length = wire.length := List.length_map _
  have bound := data.endPtr
  have seen : consistent es init := by
    refine ⟨length.trans (by rw [eq, Nat.zero_add]), zero, ?_⟩
    cases h : wire with
    | nil => simp [bytes, h, consistent]
    | cons b tail =>
      simp only [bytes, h, List.map_cons, List.head?_cons, RVReader.visit, List.cons_append,
        List.nil_append, Nat.zero_add, Nat.add_zero, show b.val.toUInt8.toNat = b.val by simp]
      have sep := data.away
      rw [h, List.length_cons] at sep
      refine ⟨base, ?_, trivial⟩
      rw [read_away _ _ _ _ _ _ (by omega)]
      exact (read_same _ _ (fun p lo hi => setup p (by omega))).trans (data.bytes 0 b (by rw [h]; rfl))
  have leaf := RVReader.call_byte (args s f) (f+8) (f+39) src 0 bytes
    (by omega) (by omega) (by omega) (by omega)
  rw [call, put_same (show args s f 10 = f+8 from rfl), put_same (show args s f 11 = f+39 from rfl)] at leaf
  obtain ⟨t, j, fuel, prot, val, run⟩ := compose_drive (spare := k) byteAt leaf seen
    (pc := 63) rfl (by rw [words]; decide) (by decide)
  have keep : Scratch f m after := by
    refine setup.trans ?_
    intro p hp
    unfold after es RVReader.byteEvents
    cases bytes <;> simp only [RVReader.header, List.head?_nil, List.head?_cons, RVReader.visit,
      List.cons_append, List.nil_append, applyStores]
    repeat' rw [store_outside _ _ _ _ _ (by omega)]
  refine ⟨j, t, after, fuel, ?_, ?_, keep, ?_, ?_⟩
  · rw [invoke rv s (k+12), sp, ptr, size, words]
    have plus (i : Nat) (hi : i ≤ 39) : rv.plus f i = f+i := Nat.mod_eq_of_lt (by omega)
    simp (disch := decide) only [plus, Trace.drive]
    rw [show rv.plus (s 12) 0 = s 12 from Nat.mod_eq_of_lt (fits _ (by decide)),
      show rv.plus (s 10) 0 = s 10 from Nat.mod_eq_of_lt (fits _ (by decide)),
      show rv.plus (s 13) 0 = s 13 from Nat.mod_eq_of_lt (fits _ (by decide))]
    exact run
  · intro i ne hi
    rw [prot i hi]
    simp [volatile] at hi
    simp only [args, put, if_neg ne, if_neg (show i ≠ 10 by omega), if_neg (show i ≠ 11 by omega)]
  · rw [val]
    unfold bytes
    cases wire <;> rfl
  intro b tail h
  have sep := data.away
  rw [h, List.length_cons] at sep len bound
  have final : after = storeLE (storeLE init 8 (f+24) 1) 1 (f+39) b.val := by
    unfold after es bytes
    rw [h]
    simp only [RVReader.byteEvents, RVReader.header, List.head?_cons, RVReader.visit,
      List.map_cons, List.cons_append, List.nil_append, applyStores, show b.val.toUInt8.toNat = b.val by simp]
  refine ⟨by rw [final]; exact read_store _ _ _ _ b.isLt, room, by omega, by omega,
    by omega, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hx
    rw [show src+1+i = src+(i+1) by omega]
    exact (read_same _ _ (fun p lo hi => keep p (by omega))).trans (data.bytes (i+1) x (by simpa [h]))
  · rw [final, read_away _ _ _ _ _ _ (by omega), read_away _ _ _ _ _ _ (by omega), base]
  · rw [final, read_away _ _ _ _ _ _ (by omega), read_away _ _ _ _ _ _ (by omega), length,
      h, List.length_cons, Nat.add_comm]
  · rw [final, read_away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)

end RegScript.RVReserve
