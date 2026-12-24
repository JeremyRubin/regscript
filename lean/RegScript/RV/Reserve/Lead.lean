import RegScript.RV.Reserve.Reader
import RegScript.RVReader

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def args (s : Registers) (f : Nat) :=
  put (put (put (put s 10 (f+24)) 11 (f+55)) 1 (address 77)) 1 (address 79)

private theorem byteAt : embedded (load rsByteBytes 0) code 131 = true := by decide +kernel

private theorem invoke (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+7) 72 s =
      (.write 8 (a.plus (s 2) 24) (s 11) <|
      .write 8 (a.plus (s 2) 32) (s 12) <|
      .write 8 (a.plus (s 2) 40) 0 <|
      let t := put (put s 10 (a.plus (s 2) 24)) 11 (a.plus (s 2) 55)
      dispatch code.length (jalrTarget (address 77) 216) (put (put t 1 (address 77)) 1 (address 79))
        (execute a code k)) := by rfl

structure Backed (m : RAM) (f src : Nat) (wire : List Byte) : Prop where
  endPtr : src+wire.length ≤ 2^64
  away : src+wire.length ≤ f ∨ f+160 ≤ src
  bytes : ∀ i b, wire[i]? = some b → readLE m 1 (src+i) = b.val

/-- Install the reader and fetch the packed header byte at offset 55. -/
theorem drive_lead {s : Registers} {f src : Nat} {m : RAM} {wire : List Byte} (k : Nat)
    (room : f+160 < 2^64) (sp : s 2 = f) (ptr : s 11 = src) (size : s 12 = wire.length)
    (safe : src < 2^64) (len : wire.length < 2^64) (data : Backed m f src wire) :
    ∃ j t after, k ≤ j ∧ (execute rv code (k+19) 72 s).drive m =
        (execute rv code j 79 t).drive after ∧
      Restores s t ∧ Scratch f m after ∧
      t 10 = (if wire.isEmpty then 0 else 1) ∧
      ∀ b tail, wire = b :: tail → readLE after 1 (f+55) = b.val ∧ Reader after f src 1 tail := by
  let init := storeLE (storeLE (storeLE m 8 (f+24) src) 8 (f+32) wire.length) 8 (f+40) 0
  let bytes := wire.map (fun b => b.val.toUInt8)
  let es := RVReader.byteEvents (f+24) (f+55) src 0 bytes
  let after := applyStores es init
  have setup : Scratch f m init := by
    intro p hp
    unfold init
    repeat' rw [store_outside _ _ _ _ _ (by omega)]
  have base : readLE init 8 (f+24) = src := by
    unfold init
    rw [read_away _ _ _ _ _ _ (by omega), read_away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ safe
  have length : readLE init 8 (f+32) = wire.length := by
    unfold init
    rw [read_away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ len
  have zero : readLE init 8 (f+40) = 0 := read_store _ _ _ _ (by decide)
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
  have leaf := RVReader.call_byte (args s f) (f+24) (f+55) src 0 bytes
    (by omega) (by omega) (by omega) (by omega)
  rw [call, put_same (show args s f 10 = f+24 from rfl), put_same (show args s f 11 = f+55 from rfl)] at leaf
  obtain ⟨t, j, fuel, prot, val, run⟩ := compose_drive (spare := k) byteAt leaf seen
    (pc := 79) rfl (by rw [words]; decide) (by decide)
  have keep : Scratch f m after := by
    refine setup.trans ?_
    intro p hp
    unfold after es RVReader.byteEvents
    cases bytes <;> simp only [RVReader.header, List.head?_nil, List.head?_cons, RVReader.visit,
      List.cons_append, List.nil_append, applyStores]
    repeat' rw [store_outside _ _ _ _ _ (by omega)]
  refine ⟨j, t, after, fuel, ?_, ?_, keep, ?_, ?_⟩
  · rw [invoke rv s (k+12), sp, ptr, size, words]
    have plus (i : Nat) (hi : i ≤ 55) : rv.plus f i = f+i := Nat.mod_eq_of_lt (by omega)
    simp (disch := decide) only [plus, Trace.drive]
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
  have final : after = storeLE (storeLE init 8 (f+40) 1) 1 (f+55) b.val := by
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

private def countArgs (s : Registers) (f : Nat) :=
  put (put (put (put s 10 (f+24)) 11 (f+54)) 1 (address 103)) 1 (address 105)

private theorem invokeCount (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 101 s =
      let t := put (put s 10 (a.plus (s 2) 24)) 11 (a.plus (s 2) 54)
      dispatch code.length (jalrTarget (address 103) 112) (put (put t 1 (address 103)) 1 (address 105))
        (execute a code k) := by rfl

/-- The second byte call consumes the extended routine count without
overwriting the contribution stored before the reader. -/
theorem drive_count {s : Registers} {f src pos : Nat} {m : RAM} {wire : List Byte} (k : Nat)
    (reader : Reader m f src pos wire) (sp : s 2 = f) :
    ∃ j t after, k ≤ j ∧ (execute rv code (k+16) 101 s).drive m =
        (execute rv code j 105 t).drive after ∧
      Restores s t ∧ Scratch f m after ∧ t 10 = (if wire.isEmpty then 0 else 1) ∧
      ∀ b tail, wire = b :: tail → readLE after 1 (f+54) = b.val ∧
        readLE after 4 (f+20) = readLE m 4 (f+20) := by
  let bytes := wire.map (fun b => b.val.toUInt8)
  let es := RVReader.byteEvents (f+24) (f+54) src pos bytes
  let after := applyStores es m
  have room := reader.room
  have eq : bytes.length = wire.length := List.length_map _
  have len := reader.len
  have bound := reader.endPtr
  have seen : consistent es m := by
    refine ⟨reader.size.trans (by rw [eq]), reader.cursor, ?_⟩
    cases h : wire with
    | nil => simp [bytes, h, consistent]
    | cons b tail =>
      simp only [bytes, h, List.map_cons, List.head?_cons, RVReader.visit, List.cons_append,
        List.nil_append, show b.val.toUInt8.toNat = b.val by simp]
      have sep := reader.away
      rw [h, List.length_cons] at sep
      refine ⟨reader.base, ?_, trivial⟩
      rw [read_away _ _ _ _ _ _ (by omega)]
      exact reader.data 0 b (by rw [h]; rfl)
  have leaf := RVReader.call_byte (countArgs s f) (f+24) (f+54) src pos bytes
    (by omega) (by omega) (by omega) (by omega)
  rw [call, put_same (show countArgs s f 10 = f+24 from rfl),
    put_same (show countArgs s f 11 = f+54 from rfl)] at leaf
  obtain ⟨t, j, fuel, prot, val, run⟩ := compose_drive (spare := k) byteAt leaf seen
    (pc := 105) rfl (by rw [words]; decide) (by decide)
  have keep : ∀ p, p < f+40 ∨ f+56 ≤ p → after p = m p := by
    intro p hp
    unfold after es RVReader.byteEvents
    cases bytes <;> simp only [RVReader.header, List.head?_nil, List.head?_cons, RVReader.visit,
      List.cons_append, List.nil_append, applyStores]
    repeat' rw [store_outside _ _ _ _ _ (by omega)]
  refine ⟨j,t,after,fuel,?_,?_,fun p h => keep p (by omega),?_,?_⟩
  · rw [invokeCount rv s (k+12), sp, words,
      show rv.plus f 24 = f+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus f 54 = f+54 from Nat.mod_eq_of_lt (by omega)]
    exact run
  · intro i ne hi
    rw [prot i hi]
    simp [volatile] at hi
    simp only [countArgs, put, if_neg ne, if_neg (show i ≠ 10 by omega), if_neg (show i ≠ 11 by omega)]
  · rw [val]
    unfold bytes
    cases wire <;> rfl
  intro b tail h
  refine ⟨?_,read_same _ _ fun p lo hi => keep p (by omega)⟩
  unfold after es bytes
  rw [h]
  simp only [RVReader.byteEvents, RVReader.header, List.head?_cons, RVReader.visit,
    List.map_cons, List.cons_append, List.nil_append, applyStores, show b.val.toUInt8.toNat = b.val by simp]
  exact read_store _ _ _ _ b.isLt

end RegScript.RVReserve
