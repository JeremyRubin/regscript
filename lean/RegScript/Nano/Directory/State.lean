import RegScript.Nano.Directory.Machine
import RegScript.Nano.Directory.Position

namespace RegScript.NanoBase.DirectoryMachine

/-- Only the live prefix of the immutable backing vector participates
in directory parsing; garbage after it is unconstrained. -/
def wire (st : DirectoryFile.State cap rows) := (st.bytes.toList.take (st.word live).toNat).map UInt8.toFin

theorem readValue_eq (st : DirectoryFile.State cap rows) (fit : (st.word live).toNat≤cap) :
    readValue st = DirectoryPosition.read (wire st) (st.word position).toNat := by
  let pos := (st.word position).toNat
  let n := (st.word live).toNat
  let buf := st.bytes.toList.take n
  let bs := buf.drop pos
  have count : buf.length = n := by simp [buf,n,fit]
  have len : (wire st).length=n := by simpa only [wire,List.length_map] using count
  have field := ReleaseBatch.u32_native bs
  rw [Header.read_u32_eq] at field
  change (ReleaseBatch.u32 bs).map (fun (v,rest) => (v,rest.map UInt8.toFin)) =
    Header.readU32 (bs.map UInt8.toFin) at field
  have payload : (wire st).drop pos = bs.map UInt8.toFin := by simp [wire,bs,buf,n]
  unfold DirectoryPosition.read
  change (ReleaseBatch.u32 bs).map (fun (v,rest) => (v,pos+(n-pos-rest.length))) = _
  rw [payload,←field,len]
  cases read : ReleaseBatch.u32 bs with
  | none => rfl
  | some p =>
    obtain ⟨v,rest⟩ := p
    have tail := (ReleaseBatch.u32_suffix read).length_le
    have available : bs.length=n-pos := by simp [bs,count]
    have inside : pos≤n := by
      by_cases h : pos≤n
      · exact h
      · have empty : bs=[] := List.drop_eq_nil_of_le (by show buf.length≤pos; omega)
        simp [empty,ReleaseBatch.u32,ReleaseBatch.readDigits] at read
    simp only [Option.map_some,List.length_map,Option.some.injEq,Prod.mk.injEq,true_and]
    omega

end RegScript.NanoBase.DirectoryMachine
