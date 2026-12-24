import RegScript.Nano.Batch.Policy
import RegScript.Nano.Control.RecordLayout

namespace RegScript.NanoBase.BatchWire
open ReleaseControl BatchPolicy

abbrev size := 32 + (64*32 + (32 + (255*32 + (255+1))))

def data (d : Directory) (mode : Option Nat) : Frame size :=
  Product.pack (fun i => d.banks.length.testBit i.val) <|
  Product.pack (Compile.pack fun r i => ((d.banks[r.val]?.map ReleaseDirectory.Bank.cursorCount).getD 0).testBit i.val) <|
  Product.pack (fun i => d.routines.length.testBit i.val) <|
  Product.pack (Compile.pack fun r i => (d.arities[r.val]?.getD 0).testBit i.val) <|
  Product.pack (fun i => callMarker d mode i.val) (fun _ => mode.isSome)

def pins (l : Layout size m) : Pins m :=
  let rows := l.inside (Product.right 32 (64*32 + (32 + (255*32 + (255+1)))))
  let routines := rows.inside (Product.right (64*32) (32 + (255*32 + (255+1))))
  let arities := routines.inside (Product.right 32 (255*32 + (255+1)))
  let markers := arities.inside (Product.right (255*32) (255+1))
  { banks i := l.pin ((Product.left 32 _).pin i)
    counts r i := rows.pin ((Product.left (64*32) _).pin (Compile.wire r i))
    routines i := routines.pin ((Product.left 32 _).pin i)
    arity r i := arities.pin ((Product.left (255*32) _).pin (Compile.wire r i))
    marker r := markers.pin ((Product.left 255 1).pin r)
    definition := markers.pin ((Product.right 255 1).pin 0) }

theorem value_eq (pins : Fin 32 → Fin m) (f : Frame m) (v : Nat)
    (fit : v<2^32) (bits : ∀ i, f (pins i) = v.testBit i.val) :
    (PinnedWord.value pins f).toNat = v := by
  have word : PinnedWord.value pins f = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [PinnedWord.value,CandidateProbe.bits_at _ ⟨i,hi⟩,BitVec.getLsbD_ofNat]
    simp only [bits,hi,decide_true,Bool.true_and]
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

private theorem count_bound (banks : List ReleaseDirectory.Bank) (i : Nat) (b : ReleaseDirectory.Bank)
    (mem : b ∈ banks) :
    b.cursorCount ≤ ((banks.zipIdx i).flatMap fun (item,id) => List.replicate item.cursorCount id.toUInt8).length := by
  induction banks generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.zipIdx_cons,List.flatMap_cons,List.length_append,List.length_replicate]
    rcases List.mem_cons.mp mem with e | tail
    · subst x; omega
    · exact Nat.le_trans (ih _ tail) (Nat.le_add_left ..)

private theorem read (s : Compile.State r w) (row : Fin r) (i : Fin w) :
    Compile.pack s (Compile.wire row i) = s row i := by
  exact congrFun (congrFun (Compile.view_pack s) row) i

theorem ready (l : Layout size m) (f : Frame m) (d : Directory) (mode : Option Nat)
    (valid : Valid d) (held : l.get f = data d mode) :
    BatchContext.Ready (ports (pins l)) f d mode := by
  apply BatchPolicy.ready _ _ _ _ valid
  have bit (i : Fin size) : f (l.pin i) = data d mode i := congrFun held i
  have banks := valid.banks
  have routines := valid.routines
  constructor
  · apply value_eq _ _ _ (by omega)
    intro i; simp [pins,bit,data]
  · intro i b ok
    have mem := List.mem_of_getElem? ok
    have le : b.cursorCount ≤ d.cursorBanks.length := count_bound d.banks 0 b mem
    have := valid.cursors
    apply value_eq _ _ _ (by omega)
    intro j; simp [pins,Layout.inside,bit,data,read,ok]
  · apply value_eq _ _ _ (by omega)
    intro i; simp [pins,Layout.inside,bit,data]
  · intro i a ok
    have := valid.arity a (List.mem_of_getElem? ok)
    apply value_eq _ _ _ (by omega)
    intro j; simp [pins,Layout.inside,bit,data,read,ok]
  · intro i; simp [pins,Layout.inside,bit,data]
  · simp [pins,Layout.inside,bit,data]

end RegScript.NanoBase.BatchWire
