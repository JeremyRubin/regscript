import Zstd.Huffman.HistogramState

/-! The six stores omit padding before the array. Once the histogram
    is zero the two weight sources share the same counting loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Histogram

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {t : Registers} {m : RAM}
  {start fuel : Nat} {ws : List Nat}

def cleared (t : Registers) (m : RAM) :=
  let a := storeLE (storeLE m 8 (t 2+504) 0) 8 (t 2+512) 0
  let a := storeLE (storeLE a 8 (t 2+472) 0) 8 (t 2+480) 0
  storeLE (storeLE a 8 (t 2+488) 0) 8 (t 2+496) 0

private theorem storeZero (m : RAM) (n a p : Nat) :
    storeLE m n a 0 p = if a ≤ p ∧ p < a+n then 0 else m p := by
  induction n generalizing a with
  | zero => rw [storeLE,if_neg (by omega)]
  | succ n ih =>
    simp only [storeLE,Nat.zero_div,ih]
    split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

theorem cleared.read (t : Registers) (m : RAM) : Bins t m (cleared t m) [] := by
  constructor
  · intro x hx
    refine (read_same (other := fun _ => 0) 4 _ ?_).trans (by rfl)
    intro p lo hi
    unfold slot at lo hi
    simp only [cleared,storeZero]
    repeat' first | rfl | split | omega
  intro p away
  simp only [cleared,storeZero]
  repeat' first | rfl | split | omega

theorem Code.clearBins (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+303) t m)
    (top : t 2+520 < 2^64) :
    Link.AtPC text domain s (fuel+6) (start+309) t (cleared t m) := by
  have addr (x : Nat) (small : x ≤ 512) : rv.plus (t 2) x = t 2+x := Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.clear,addr 504 (by decide),addr 512 (by decide),addr 472 (by decide),
    addr 480 (by decide),addr 488 (by decide),addr 496 (by decide)]
  iterate 6 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

private theorem setupFields (op : Alu) (t : Registers) :
    let v := setup op t
    v 20 = op.plus (t 20) (op.left (op.plus 0 5) 10) ∧ v 12 = op.plus (t 22) (t 21) ∧
    v 23 = op.minus (t 23) (t 21) ∧ v 5 = op.plus 0 11 ∧ v 6 = op.plus 0 1 ∧
    v 7 = op.plus (t 2) 472 ∧ v 16 = op.plus 0 0 ∧ v 17 = op.plus (t 2) 212 ∧
    v 28 = op.plus (t 15) 0 ∧ Keep t v := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j free
  simp at free
  simp only [setup,put,free,↓reduceIte]

theorem Input.setupState (h : Input domain t m ws) :
    State t (setup rv t) [] ws.length := by
  have := h.count
  have := h.small
  have := h.top
  have := h.endPtr
  have := h.enough
  have left : rv.minus (t 23) (t 21) = t 23-t 21 := by
    change sub _ _ = _
    unfold sub
    omega
  obtain ⟨work,next,remaining,limit,one,table,total,cursor,count,keep⟩ := setupFields rv t
  exact ⟨⟨keep,work.trans (Nat.mod_eq_of_lt h.work),next.trans (Nat.mod_eq_of_lt (by omega)),
    remaining.trans left⟩,limit,one,table.trans (Nat.mod_eq_of_lt (by omega)),total,
    cursor.trans (Nat.mod_eq_of_lt (by omega)),count.trans
      ((show rv.plus (t 15) 0 = t 15 from Nat.mod_eq_of_lt (by omega)).trans h.count),
    by decide,rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Histogram
