import RegScript.RV.Reserve.Entry
import RegScript.RVUlebMemory

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Reader (m : RAM) (f src pos : Nat) (wire : List Byte) : Prop where
  room : f+160 < 2^64
  len : pos+wire.length < 2^64
  endPtr : src+(pos+wire.length) ≤ 2^64
  away : src+pos+wire.length ≤ f ∨ f+160 ≤ src+pos
  data : ∀ i b, wire[i]? = some b → readLE m 1 (src+pos+i) = b.val
  base : readLE m 8 (f+24) = src
  size : readLE m 8 (f+32) = pos+wire.length
  cursor : readLE m 8 (f+40) = pos

theorem read_away (m : RAM) (n a v w b : Nat) (sep : b+w ≤ a ∨ a+n ≤ b) :
    readLE (storeLE m n a v) w b = readLE m w b :=
  read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)

theorem Reader.store {m : RAM} {f src pos : Nat} {wire : List Byte}
    (r : Reader m f src pos wire) (v : Nat) : Reader (storeLE m 4 (f+20) v) f src pos wire := by
  refine ⟨r.room, r.len, r.endPtr, r.away, ?_, ?_, ?_, ?_⟩
  · intro i b h
    have := r.away
    obtain ⟨_, _⟩ := List.getElem?_eq_some_iff.mp h
    exact (read_away _ _ _ _ _ _ (by omega)).trans (r.data _ _ h)
  · exact (read_away _ _ _ _ _ _ (by omega)).trans r.base
  · exact (read_away _ _ _ _ _ _ (by omega)).trans r.size
  · exact (read_away _ _ _ _ _ _ (by omega)).trans r.cursor

private theorem ulebAt : embedded (load ulebBytes 0) code 143 = true := by decide +kernel

private def args (s : Registers) (f : Nat) :=
  put (put (put (put s 10 (f+24)) 11 (f+20)) 1 (address 93)) 1 (address 95)

private theorem invoke (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 91 s =
      let t := put (put s 10 (a.plus (s 2) 24)) 11 (a.plus (s 2) 20)
      dispatch code.length (jalrTarget (address 93) 200) (put (put t 1 (address 93)) 1 (address 95))
        (execute a code k) := by rfl

/-- A successful ULEB read preserves the initial header byte and leaves
the reader positioned at the optional extended routine count. -/
theorem drive_uleb {m : RAM} {f src pos : Nat} {wire : List Byte} {s : Registers} (k : Nat)
    (reader : Reader m f src pos wire) (sp : s 2 = f) :
    let parsed := Header.readU32 wire
    ∃ j t after, k ≤ j ∧ (execute rv code (k+58) 91 s).drive m =
        (execute rv code j 95 t).drive after ∧
      Restores s t ∧ Scratch f m after ∧ t 10 = (if parsed.isSome then 1 else 0) ∧
      ∀ n tail, parsed = some (n, tail) → readLE after 4 (f+20) = n ∧
        readLE after 1 (f+55) = readLE m 1 (f+55) ∧
        ∃ next, Reader after f src next tail := by
  intro parsed
  let count := min 5 (min wire.length ((wire.takeWhile (fun b => !(b.val < 128))).length + 1))
  let es := RVUleb.events (f+24) (f+20) src pos wire count (parsed.map Prod.fst)
  let after := applyStores es m
  have room := reader.room
  have small (v : Nat) (h : parsed.map Prod.fst = some v) : v < 2^32 := by
    obtain ⟨⟨n, tail⟩, ok, rfl⟩ := Option.map_eq_some_iff.mp h
    exact of_decide_eq_true (Option.filter_eq_some_iff.mp ok).2
  have away := reader.away
  have bounded : count ≤ wire.length := by unfold count; omega
  obtain ⟨consistent, cursor, word, keep⟩ := RVUleb.memory (r := f+24) (out := f+20)
    reader.len bounded (by omega) (by omega) reader.data reader.base reader.size reader.cursor small
  obtain ⟨leaf, suffix⟩ := RVUleb.call_wire (args s f) (f+24) (f+20) src pos wire
    (by omega) (by omega) reader.len reader.endPtr
  rw [call, put_same (show args s f 10 = f+24 from rfl), put_same (show args s f 11 = f+20 from rfl)] at leaf
  obtain ⟨t, j, fuel, prot, val, run⟩ := compose_drive (spare := k) ulebAt leaf consistent
    (pc := 95) rfl (by rw [words]; decide) (by decide)
  refine ⟨j, t, after, fuel, ?_, ?_, ?_, val, ?_⟩
  · rw [invoke rv s (k+54), sp,
      show rv.plus f 24 = f+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus f 20 = f+20 from Nat.mod_eq_of_lt (by omega)]
    rw [words]
    exact run
  · intro i ne hi
    rw [prot i hi]
    simp [volatile] at hi
    simp only [args, put, if_neg ne, if_neg (show i ≠ 10 by omega), if_neg (show i ≠ 11 by omega)]
  · exact fun p h => keep p (by omega) (by omega)
  intro n tail ok
  have amount := word n (by rw [ok]; rfl)
  have size : readLE after 8 (f+32) = pos+wire.length :=
    (read_same 8 (f+32) (fun p lo hi => keep p (by omega) (by omega))).trans reader.size
  change parsed = (parsed.map Prod.fst).map (fun v => (v, wire.drop count)) at suffix
  rw [ok] at suffix
  have rest : tail = wire.drop count := congrArg Prod.snd (Option.some.inj suffix)
  refine ⟨amount, read_same _ _ (fun p lo hi => keep p (by omega) (by omega)), pos+count, ?_⟩
  rw [rest]
  have extent : pos+count+(wire.drop count).length = pos+wire.length := by
    rw [List.length_drop]; omega
  refine ⟨room, extent.symm ▸ reader.len, ?_, ?_, ?_, ?_, size.trans extent.symm, cursor⟩
  · rw [extent]; exact reader.endPtr
  · omega
  · intro i b hit
    rw [List.getElem?_drop] at hit
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    rw [show src+(pos+count)+i=src+pos+(count+i) by omega]
    exact (read_same _ _ fun p lo hi => keep p (by omega) (by omega)).trans (reader.data _ _ hit)
  · exact (read_same _ _ fun p lo hi => keep p (by omega) (by omega)).trans reader.base

end RegScript.RVReserve
