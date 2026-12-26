import SourceSlotWidth
import ExecBankPopSlot

/-! All three slot formats produce the same pointer and length registers
  before the count and head are updated. -/
namespace RegScript.RV64.SailProof.BankOp.Pop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel op lengths arena first count row capacity p n j : Nat}
  {b : ReleaseDirectory.Bank} {xs : Bytes}

def Found (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc start : Nat)
    (m : RAM) (op row first capacity count p n : Nat) :=
  ∃ fuel t, Current domain v t pc m op row first capacity count ∧
    t 17 = p ∧ t 14 = n ∧ Link.AtPC text domain s fuel (start+268) t m

private theorem Code.sideLength (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+126) w m)
    (c : Current domain v w pc m op row first capacity count)
    (table : w 5 = lengths) (idx : w 6 = j) (ptr : w 17 = p) (small : j < 520000)
    (room : lengths+2*j+2 ≤ 2^64) (mapped : Mapped domain 2 (lengths+2*j))
    (size : readLE m 2 (lengths+2*j) = n) :
    Found text domain s v pc start m op row first capacity count p n := by
  have offset : rv.right (rv.left j 32) 31 = 2*j := by
    simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have live (alu : Alu) : Current domain v (external alu w n) pc m op row first capacity count := by
    unfold external
    iterate 4 refine Current.temp ?_ _ _ (by decide)
    exact c
  refine ⟨fuel+5, _, live rv, ptr, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.side, table, idx, offset,
    show rv.plus lengths (2*j) = lengths+2*j from Nat.mod_eq_of_lt (by omega),
    show rv.plus (lengths+2*j) 0 = lengths+2*j from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load mapped size (Link.Reaches.tail _ _ _ _)

private theorem Code.prefixLength (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+263) w m)
    (c : Current domain v w pc m op row first capacity count)
    (ptr : w 17 = p) (room : p+2 < 2^64) (mapped : Mapped domain 2 p)
    (size : readLE m 2 p = n) :
    Found text domain s v pc start m op row first capacity count (p+2) n := by
  have live (alu : Alu) (x y : Nat) :
      Current domain v (prefixed alu w x y) pc m op row first capacity count := by
    unfold prefixed
    iterate 5 refine Current.temp ?_ _ _ (by decide)
    exact c
  have out : rv.plus (w 17) 2 = p+2 := by rw [ptr]; exact Nat.mod_eq_of_lt room
  refine ⟨fuel+5, _, live rv (readLE m 1 (p+1)) (readLE m 1 p), out, (SourceOp.joinedLength m p).trans size, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.inlineSize, ptr, show rv.plus p 1 = p+1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun r lo hi => mapped r (by omega) (by omega))
    (rfl : readLE m 1 (p+1) = _) (Link.Reaches.load (fun r lo hi => mapped r lo (by omega))
      (rfl : readLE m 1 p = _) (Link.Reaches.tail _ _ _ _))

private theorem Code.declared (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+260) w m)
    (c : Current domain v w pc m op row first b.capacity count)
    (rowData : SourceOp.Row domain m row arena b first count)
    (ptr : w 17 = p) (step : w 14 = b.stride) :
    ∃ t, Current domain v t pc m op row first b.capacity count ∧ t 17 = p ∧ t 14 = b.stride ∧
      Link.AtPC text domain s (fuel+3) (if b.stride = b.width then start+268 else start+263) t m := by
  have := rowData.room
  have := rowData.limit
  have := Nat.mul_le_mul_right b.stride (show 1 ≤ b.capacity by have := rowData.cursor; omega)
  have width : b.width < 1024 := Nat.mod_lt _ (by decide)
  have signed : rv.signed 32 b.width = b.width := if_pos (by omega)
  have stride : rv.addWord b.stride 0 = b.stride := by
    change sx 32 ((b.stride+0)%2^32) = _
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
  have live := (c.temp 5 b.width (by decide)).temp 6 b.stride (by decide)
  refine ⟨_, live, ptr, step, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.width, c.address, step, stride,
    show rv.plus row 16 = row+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => rowData.mapped k (by omega) (by omega)) rowData.width ?_
  dsimp only
  rw [signed]
  change Link.Reaches _ (if b.stride = b.width then _ else _) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.span {machine out : Nat} (code : Code (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if lengths = 0 then start+260 else start+126) w m)
    (c : Current domain v w pc m op row first b.capacity count)
    (data : SourceOp.Row domain m row arena b first count)
    (table : w 5 = lengths) (idx : w 6 = j) (step : w 14 = b.stride)
    (ptr : w 17 = p) (small : j < b.capacity)
    (stored : SourceOp.Stored domain m machine out lengths j p b xs) :
    Found text domain s v pc start m op row first b.capacity count
      (SourceOp.payloadPtr b lengths p) xs.length := by
  cases stored with
  | table present room mapped size _ _ _ =>
    rw [if_neg present] at hit
    rw [SourceOp.payloadPtr, if_neg (fun h => present h.1)]
    exact code.sideLength image hit c table idx ptr (Nat.lt_of_lt_of_le small data.small) room mapped size
  | fixed absent fixed size _ _ _ =>
    rw [if_pos absent] at hit
    obtain ⟨t, current, pointer, stride, next⟩ := code.declared image hit c data ptr step
    rw [if_pos fixed] at next
    rw [SourceOp.payloadPtr, if_neg (fun h => h.2 fixed)]
    exact ⟨_, t, current, pointer, stride.trans (fixed.trans size), next⟩
  | prefixed absent variableWidth mapped size input _ _ =>
    rw [if_pos absent] at hit
    obtain ⟨t, current, pointer, _, next⟩ := code.declared image hit c data ptr step
    rw [if_neg variableWidth] at next
    rw [SourceOp.payloadPtr, if_pos ⟨absent,variableWidth⟩]
    have := input.room
    exact code.prefixLength image next current pointer (by omega) mapped size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Pop
