import RegScript.Nano.Directory.Refinement

namespace RegScript.NanoBase.DirectoryMachine
open CandidateProbe DirectorySpans
set_option maxRecDepth 4096

private def bankField (b : ReleaseDirectory.Bank) (i : Fin 5) : Nat :=
  (#v[b.offset,b.capacity,b.widthWord,b.stride,b.cursorCount] : Vector Nat 5)[i]

private def spanField (s : Span) (i : Fin 2) : Nat := (#v[s.start,s.size] : Vector Nat 2)[i]

/-- The two parser temporaries and inactive table rows are private. -/
def reportedWord (len : Nat) (p : Plan) (cost : Nat) (r : Row) : Option Nat :=
  if inHeader : r.val<9 then (#v[some len,some p.main.start,some p.banks.length,some p.bankBytes,none,none,
    some p.routines.length,some p.main.size,some cost] : Vector (Option Nat) 9)[r.val]'inHeader
  else if r.val<329 then
    p.banks[(r.val-9)/5]?.map fun b => bankField b ⟨(r.val-9)%5,Nat.mod_lt _ (by decide)⟩
  else if r.val<839 then
    p.routines[(r.val-329)/2]?.map fun b => spanField b ⟨(r.val-329)%2,Nat.mod_lt _ (by decide)⟩
  else if r.val<1094 then (p.descriptors.map ReleaseDirectory.Descriptor.arity)[r.val-839]?
  else (p.descriptors.map ReleaseDirectory.Descriptor.returns)[r.val-1094]?

private theorem bankField_eq (st : Registers cap) (i : Fin 64) (k : Fin 5) : bankField (descriptorAt st i) k=val st (bankRow i k) := by
  obtain ⟨k,lt⟩ := k
  match k with | 0 | 1 | 2 | 3 | 4 => rfl | _+5 => omega

private theorem spanField_eq (st : Registers cap) (i : Fin 255) (k : Fin 2) :
    spanField ⟨beginAt st i,lengthAt st i⟩ k=val st (routineRow i k) := by
  obtain ⟨k,lt⟩ := k
  match k with | 0 | 1 => rfl | _+2 => omega

private theorem wordAt (st : Registers cap) (program : Bytes) (p : Plan) (cost : Nat)
    (rep : Reports (program.map UInt8.toFin) p.header st (p,cost)) (r : Row) (v : Nat)
    (read : reportedWord program.length p cost r=some v) : val st r=v := by
  obtain ⟨r,lt⟩ := r
  by_cases hd : r<9
  · have size_ := rep.input.size; rw [List.length_map] at size_
    match r with
    | 0 => cases read;exact size_.symm
    | 1 => cases read;exact rep.start.symm
    | 2 => cases read;exact rep.banks.symm
    | 3 => cases read;exact rep.arena.symm
    | 4 | 5 => contradiction
    | 6 => cases read;exact rep.routines.symm
    | 7 => cases read;exact rep.extent.symm
    | 8 => cases read;exact rep.cost.symm
    | _+9 => omega
  · unfold reportedWord at read;simp only [dif_neg hd] at read
    split at read
    · rename_i bank
      let i : Fin 64 := ⟨(r-9)/5,by omega⟩
      let k : Fin 5 := ⟨(r-9)%5,Nat.mod_lt _ (by decide)⟩
      obtain ⟨b,get,rfl⟩ := Option.map_eq_some_iff.mp read
      have in_ : i.val<p.banks.length := (List.getElem?_eq_some_iff.mp get).choose
      have bEq := Option.some.inj ((rep.descriptors i in_).symm.trans get)
      have row : bankRow i k=⟨r,lt⟩ := Fin.ext (by change 9+5*((r-9)/5)+(r-9)%5=r;omega)
      exact (congrArg (val st) row.symm).trans ((bankField_eq st i k).symm.trans (congrArg (fun z => bankField z k) bEq))
    · split at read
      · let i : Fin 255 := ⟨(r-329)/2,by omega⟩
        let k : Fin 2 := ⟨(r-329)%2,Nat.mod_lt _ (by decide)⟩
        obtain ⟨b,get,rfl⟩ := Option.map_eq_some_iff.mp read
        have in_ : i.val<p.routines.length := (List.getElem?_eq_some_iff.mp get).choose
        have bEq := Option.some.inj ((rep.spans i in_).symm.trans get)
        have row : routineRow i k=⟨r,lt⟩ := Fin.ext (by change 329+2*((r-329)/2)+(r-329)%2=r;omega)
        exact (congrArg (val st) row.symm).trans ((spanField_eq st i k).symm.trans (congrArg (fun z => spanField z k) bEq))
      · split at read
        · let i : Fin 255 := ⟨r-839,by omega⟩
          have hi := (List.getElem?_eq_some_iff.mp read).choose
          rw [List.length_map] at hi
          have row : arityRow i=⟨r,lt⟩ := Fin.ext (by change 839+(r-839)=r;omega)
          exact (congrArg (val st) row.symm).trans (Option.some.inj ((rep.arities i hi).symm.trans read))
        · let i : Fin 255 := ⟨r-1094,by change r<1349 at lt;omega⟩
          have hi := (List.getElem?_eq_some_iff.mp read).choose
          rw [List.length_map] at hi
          have row : returnsRow i=⟨r,lt⟩ := Fin.ext (by change 1094+(r-1094)=r;omega)
          exact (congrArg (val st) row.symm).trans (Option.some.inj ((rep.returns i hi).symm.trans read))

/-- Read an individual wire of the directory used by mounted operations.
Unknown padding and private parser registers are left to the scalar evaluator. -/
def readPin (cap : Nat) (program : Bytes) (p : Plan) (cost : Nat) (pin : Fin (size cap)) : Option Bool :=
  if pin.val<8*cap then program[pin.val/8]?.map fun b => b.toBitVec.getLsbD (pin.val%8)
  else let index := pin.val-8*cap
       if h : index/32<rows then (reportedWord program.length p cost ⟨index/32,h⟩).map (fun x => x.testBit (index%32)) else none

theorem readPin_eq (program : Bytes) (p : Plan) (cost : Nat) (f : Frame (size cap))
    (rep : Reports (program.map UInt8.toFin) p.header (state cap f) (p,cost)) (pin : Fin (size cap)) (bit : Bool)
    (read : readPin cap program p cost pin=some bit) : f pin=bit := by
  let st := state cap f
  unfold readPin at read
  split at read
  · rename_i inData
    obtain ⟨v,elem,rfl⟩ := Option.map_eq_some_iff.mp read
    let i : Fin cap := ⟨pin.val/8,by omega⟩
    let j : Fin 8 := ⟨pin.val%8,Nat.mod_lt _ (by decide)⟩
    have inside : i.val<program.length := (List.getElem?_eq_some_iff.mp elem).choose
    have length_ : program.length=val st live := by simpa using rep.input.size
    have bytes_ := congrArg (List.map UInt8.ofFin) rep.input.data
    change (wire st).map UInt8.ofFin=(program.map UInt8.toFin).map UInt8.ofFin at bytes_
    have id_ : UInt8.ofFin ∘ UInt8.toFin=id := by funext x;rfl
    have pref : st.bytes.toList.take program.length=program := by rw [length_];simpa [wire,List.map_map,id_] using bytes_
    have actual := congrArg (fun xs => xs[i.val]?) pref
    change (st.bytes.toList.take program.length)[i.val]?=program[i.val]? at actual
    rw [List.getElem?_take,if_pos inside,show program[i.val]?=some v from elem] at actual
    have inList : i.val<st.bytes.toList.length := by simp
    rw [List.getElem?_eq_getElem inList] at actual
    have vEq : st.bytes[i.val]=v := Option.some.inj actual
    have pinEq : (DirectoryFile.dataPin (file cap) i j)=pin := Fin.ext (by change 0+(8*(pin.val/8)+pin.val%8)=pin.val;omega)
    apply (congrArg f pinEq.symm).trans
    rw [←vEq]
    change f _=(Vector.ofFn (fun q => octet f (DirectoryFile.dataPin (file cap) q)))[i.val].toBitVec.getLsbD j.val
    rw [Vector.getElem_ofFn,octet_at]
  · rename_i words_
    dsimp only at read
    split at read
    · rename_i fit
      let r : Row := ⟨(pin.val-8*cap)/32,fit⟩
      let j : Fin 32 := ⟨(pin.val-8*cap)%32,Nat.mod_lt _ (by decide)⟩
      obtain ⟨x,got,rfl⟩ := Option.map_eq_some_iff.mp read
      have vEq := wordAt st program p cost rep r x got
      have pinEq : (words cap r).pin j=pin := Fin.ext (by change 8*cap+32*((pin.val-8*cap)/32)+(pin.val-8*cap)%32=pin.val;omega)
      rw [←vEq]
      exact (congrArg f pinEq.symm).trans (bits_at ((words cap r).get f) j).symm
    · contradiction

end RegScript.NanoBase.DirectoryMachine
