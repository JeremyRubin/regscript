import RegScript.RV.Reserve.Entry
import RegScript.RVUlebMemory

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Scratch (f : Nat) (m after : RAM) : Prop :=
  ∀ p, p < f+8 ∨ f+40 ≤ p → after p = m p

theorem Scratch.trans {f : Nat} {a b c : RAM} (ab : Scratch f a b)
    (bc : Scratch f b c) : Scratch f a c := fun p h => (bc p h).trans (ab p h)

structure Reader (m : RAM) (f src pos : Nat) (wire : List Byte) : Prop where
  room : f+128 < 2^64
  len : pos+wire.length < 2^64
  endPtr : src+(pos+wire.length) ≤ 2^64
  away : src+pos+wire.length ≤ f ∨ f+128 ≤ src+pos
  data : ∀ i b, wire[i]? = some b → readLE m 1 (src+pos+i) = b.val
  base : readLE m 8 (f+8) = src
  size : readLE m 8 (f+16) = pos+wire.length
  cursor : readLE m 8 (f+24) = pos

theorem read_away (m : RAM) (n a v w b : Nat) (sep : b+w ≤ a ∨ a+n ≤ b) :
    readLE (storeLE m n a v) w b = readLE m w b :=
  read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)

theorem Reader.store {m : RAM} {f src pos : Nat} {wire : List Byte}
    (r : Reader m f src pos wire) (v : Nat) : Reader (storeLE m 4 (f+32) v) f src pos wire := by
  refine ⟨r.room, r.len, r.endPtr, r.away, ?_, ?_, ?_, ?_⟩
  · intro i b h
    have := r.away
    obtain ⟨_, _⟩ := List.getElem?_eq_some_iff.mp h
    exact (read_away _ _ _ _ _ _ (by omega)).trans (r.data _ _ h)
  · exact (read_away _ _ _ _ _ _ (by omega)).trans r.base
  · exact (read_away _ _ _ _ _ _ (by omega)).trans r.size
  · exact (read_away _ _ _ _ _ _ (by omega)).trans r.cursor

private theorem ulebAt : embedded (load ulebBytes 0) code 128 = true := by decide +kernel

private def args (s : Registers) (f : Nat) :=
  put (put (put (put s 10 (f+8)) 11 (f+32)) 1 (address 74)) 1 (address 76)

private theorem invoke (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 72 s =
      let t := put (put s 10 (a.plus (s 2) 8)) 11 (a.plus (s 2) 32)
      dispatch code.length (jalrTarget (address 74) 216) (put (put t 1 (address 74)) 1 (address 76))
        (execute a code k) := by rfl

/-- A successful ULEB read leaves exactly the parser's unread byte
count. The caller uses that count to require a directory byte. -/
theorem drive_uleb {m : RAM} {f src pos : Nat} {wire : List Byte} {s : Registers} (k : Nat)
    (reader : Reader m f src pos wire) (sp : s 2 = f) :
    let parsed := Header.readU32 wire
    ∃ j t after, k ≤ j ∧ (execute rv code (k+58) 72 s).drive m =
        (execute rv code j 76 t).drive after ∧
      Restores s t ∧ Scratch f m after ∧ t 10 = (if parsed.isSome then 1 else 0) ∧
      ∀ n tail, parsed = some (n, tail) → readLE after 4 (f+32) = n ∧
        readLE after 8 (f+16) = pos+wire.length ∧
        (readLE after 8 (f+24) < pos+wire.length ↔ ¬tail.isEmpty) := by
  intro parsed
  let count := min 5 (min wire.length ((wire.takeWhile (fun b => !(b.val < 128))).length + 1))
  let es := RVUleb.events (f+8) (f+32) src pos wire count (parsed.map Prod.fst)
  let after := applyStores es m
  have room := reader.room
  have small (v : Nat) (h : parsed.map Prod.fst = some v) : v < 2^32 := by
    obtain ⟨⟨n, tail⟩, ok, rfl⟩ := Option.map_eq_some_iff.mp h
    exact of_decide_eq_true (Option.filter_eq_some_iff.mp ok).2
  have away := reader.away
  have bounded : count ≤ wire.length := by unfold count; omega
  obtain ⟨consistent, cursor, word, keep⟩ := RVUleb.memory (r := f+8) (out := f+32)
    reader.len bounded (by omega) (by omega) reader.data reader.base reader.size reader.cursor small
  obtain ⟨leaf, suffix⟩ := RVUleb.call_wire (args s f) (f+8) (f+32) src pos wire
    (by omega) (by omega) reader.len reader.endPtr
  rw [call, put_same (show args s f 10 = f+8 from rfl), put_same (show args s f 11 = f+32 from rfl)] at leaf
  obtain ⟨t, j, fuel, prot, val, run⟩ := compose_drive (spare := k) ulebAt leaf consistent
    (pc := 76) rfl (by rw [words]; decide) (by decide)
  refine ⟨j, t, after, fuel, ?_, ?_, ?_, val, ?_⟩
  · rw [invoke rv s (k+54), sp,
      show rv.plus f 8 = f+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus f 32 = f+32 from Nat.mod_eq_of_lt (by omega)]
    rw [words]
    exact run
  · intro i ne hi
    rw [prot i hi]
    simp [volatile] at hi
    simp only [args, put, if_neg ne, if_neg (show i ≠ 10 by omega), if_neg (show i ≠ 11 by omega)]
  · exact fun p h => keep p (by omega) (by omega)
  intro n tail ok
  have amount := word n (by rw [ok]; rfl)
  have size : readLE after 8 (f+16) = pos+wire.length :=
    (read_same 8 (f+16) (fun p lo hi => keep p (by omega) (by omega))).trans reader.size
  change parsed = (parsed.map Prod.fst).map (fun v => (v, wire.drop count)) at suffix
  rw [ok] at suffix
  have rest : tail = wire.drop count := congrArg Prod.snd (Option.some.inj suffix)
  refine ⟨amount, size, ?_⟩
  change readLE after 8 (f+24) = pos+count at cursor
  rw [cursor, rest]
  simp [List.isEmpty_iff]

end RegScript.RVReserve
