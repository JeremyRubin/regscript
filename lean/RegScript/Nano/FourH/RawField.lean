import RegScript.Nano.FourH.GroupedSymbol

namespace RegScript.NanoBase.Auth.RawField
open Compile BankProgram

def take (raw : Fin (8*bytes) → Fin frame) (pos width : Nat) (next : Nat → Nat → Body frame) : Body frame :=
  if fits : pos+width ≤ 8*bytes then
    let at_ := fun i : Fin width => raw ⟨pos+i.val,by have := i.isLt; omega⟩
    select ((List.finRange width).reverse.map at_) 0 (fun v => next v (pos+width))
  else .reject

theorem take_eq (bs : ByteArray) (raw : Fin (8*bs.size) → Fin frame) (pos width : Nat)
    (narrow : width ≤ 25) (next : Nat → Nat → Body frame) (f : Frame frame)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val) :
    run (take raw pos width next) f =
      (FourHWire.bits width ⟨bs,pos⟩).bind (fun (v,c) => run (next v c.bit) f) := by
  rw [FourHNative.bits_eq_peek _ narrow,take]
  by_cases fits : pos+width ≤ 8*bs.size
  · have spec : pos+width ≤ bs.size*8 := by omega
    rw [dif_pos fits,if_pos spec,select_eq]
    let v := FourHNative.peek ⟨bs,pos⟩ width
    have here (i : Fin width) : f (raw ⟨pos+i.val, by have := i.isLt; omega⟩) = v.testBit i.val :=
      (input _).trans (FourHNative.peek_bit ⟨bs,pos⟩ narrow i.isLt).symm
    have same : (List.finRange width).reverse.map Fin.val = (List.range width).reverse := by
      apply List.ext_getElem
      · simp
      · intro j hj hj'; simp [List.getElem_reverse]
    have values := readRange v width 0
    rw [←same,List.foldl_map] at values
    have little : v < 2^width := Nat.mod_lt _ (Nat.two_pow_pos _)
    simp only [Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt little] at values
    simp only [address, List.foldl_map, here, values,Option.bind_some]
    rfl
  · have spec : ¬pos+width ≤ bs.size*8 := by omega
    simp [fits,spec,run]

end RegScript.NanoBase.Auth.RawField
