import RegScript.Nano.Program.Frame
import RegScript.Nano.Admission.CandidateProbe
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.WalkStream

private def fromPin {cap : Nat} (bytes : Fin cap → Fin 8 → Fin n) (start : Nat) (i : Fin (need*8)) : Source n :=
  if fit : start+i.val/8<cap then .pin (bytes ⟨_,fit⟩ ⟨i.val%8,by omega⟩) else .literal false

/-- Read a contiguous witness payload and advance its physical cursor.
A short read rejects before writing either the payload or its cursor. -/
def take (src : Layout n m) (bytes : Fin cap → Fin 8 → Fin n) (cursor : Layout 64 m)
    (need : Nat) (out : Layout (need*8) m) : Body m :=
  if need≤cap then ProgramFrame.choose cursor.pin (cap-need) (fun pc =>
    (src.load out (fromPin bytes pc) (List.finRange _)).seq
      (cursor.link (Product.constant (fun i => (pc+need).testBit i.val)))) 64 0 (Nat.le_refl _)
  else .reject

theorem take_eq (src : Layout n m) (bytes : Fin cap → Fin 8 → Fin n) (cursor : Layout 64 m)
    (need : Nat) (out : Layout (need*8) m) (f : Frame m) (pc : Fin (2^64))
    (offset : ∀ i, f (cursor.pin i)=pc.val.testBit i.val) (apart : ∀ i, out.localPin (src.pin i)=none) :
    run (take src bytes cursor need out) f =
      if pc.val+need≤cap then some (cursor.put (out.put f (fun i => (fromPin bytes pc i).read (src.get f)))
        (fun i => (pc.val+need).testBit i.val)) else none := by
  by_cases room : need≤cap
  · rw [take,if_pos room,ProgramFrame.choose_eq _ _ _ _ _ _ _ _ offset,Nat.mod_eq_of_lt pc.isLt,Nat.zero_add]
    by_cases fits : pc.val+need≤cap
    · rw [if_pos (by omega),if_pos fits,run,Layout.load_all _ _ apart,Option.bind_some,
        Layout.link_eq,Product.constant_eq,Option.map_some]
    · rw [if_neg (by omega),if_neg fits]
  · simp [take,room,run,show ¬pc.val+need≤cap by omega]

theorem copied {bs : List UInt8} (bytes : Fin bs.length → Fin 8 → Fin n) (f : Frame n)
    (wire : ∀ i j, f (bytes i j)=bs[i.val].toBitVec.getLsbD j.val) (pc need : Nat) (room : pc+need≤bs.length) :
    (fun i : Fin (need*8) => (fromPin bytes pc i).read f) =
      Compile.pack (fun r j => bs[pc+r.val]'(by have := r.isLt; omega) |>.toBitVec.getLsbD j.val) := by
  funext i
  have h : pc+i.val/8<bs.length := by have := i.isLt; omega
  simp only [fromPin,h,dif_pos,Source.read,wire,Compile.pack]

end RegScript.NanoBase.WalkStream
