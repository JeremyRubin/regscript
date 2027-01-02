import WalkExecUnaryCode

/-! Store the selector and the second byte below the seven spills.
The format byte is ignored by the one-source operations. -/
namespace RegScript.RV64.SailProof.WalkBatch.Unary

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers}
  {pc p len start byte fuel policy addr : Nat} {m a : RAM} {b tag sel : UInt8}
  {tail rest : Bytes}

def localReader (a : RAM) (sp : Nat) (x y : UInt8) :=
  let a := storeLE a 1 (sp+16) x.toNat
  let a := storeLE a 1 (sp+17) y.toNat
  let a := storeLE a 8 (sp+24) (sp+16)
  let a := storeLE a 8 (sp+32) 2
  storeLE a 8 (sp+40) 0

variable {sp : Nat} {x y : UInt8}

theorem localReader.keep {i : Nat} (away : i < sp+16 ∨ sp+48 ≤ i) :
    localReader a sp x y i = a i := by
  unfold localReader
  iterate 5 rw [store_outside _ _ _ _ _ (by omega)]

theorem localReader.input (room : sp+112 < 2^64) :
    OperandReader (sp+24) (sp+16) 2 (localReader a sp x y) [x,y] := by
  refine ⟨by omega, by omega, .inl (by omega), by simp, ?_, ?_, ?_, ?_⟩
  · unfold localReader
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · unfold localReader
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  · exact read_store _ _ _ _ (by decide)
  intro i b present
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp present
  change i < 2 at lt
  unfold localReader
  iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · rw [read_disjoint _ _ _ _ _ _ (by simp)]
    exact read_store _ _ _ _ x.toNat_lt
  exact read_store _ _ _ _ y.toNat_lt

def adjusted (t : Registers) :=
  if t 10 < t 12 then t else put t 11 (rv.plus (t 9) 248)

theorem adjusted.frame (live : Frame domain v pc w a) :
    Frame domain v pc (adjusted (rowRegs rv w)) a := by
  have row : Frame domain v pc (rowRegs rv w) a := by
    unfold rowRegs
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact live
  unfold adjusted
  split
  · exact row
  exact row.write _ _ (by decide)

private theorem adjustedRegs (u : Registers) :
    adjusted u 10 = u 10 ∧
    adjusted u 11 = (if u 10 < u 12 then u 11 else rv.plus (u 9) 248) ∧
    adjusted u 19 = u 19 ∧ adjusted u 13 = u 13 ∧ adjusted u 2 = u 2 := by
  unfold adjusted
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem numeric (tag : UInt8) (high : 80 ≤ tag.toNat) :
    let x := rv.right tag.toNat 4
    let y := rv.plus x (2^64-5)
    y = tag.toNat/16-5 ∧ rv.byte (if y < 3 then rv.plus y 0 else rv.plus x 248) =
      (format tag).toNat := by
  have right : rv.right tag.toNat 4 = tag.toNat / 16 :=
    (show ∀ i : Fin 256, rv.right i.val 4 = i.val / 16 by decide +kernel) tag.toFin
  have first (n : Nat) (lo : 5 ≤ n) (hi : n < 16) : rv.plus n (2^64-5) = n-5 := by
    change (n + (2^64-5)) % 2^64 = _
    omega
  have := tag.toNat_lt
  dsimp only
  rw [right, first _ (by omega) (by omega)]
  exact (show ∀ i : Fin 256, 80 ≤ i.val →
    i.val/16-5 = i.val/16-5 ∧ rv.byte
      (if i.val/16-5 < 3 then rv.plus (i.val/16-5) 0 else rv.plus (i.val/16) 248) =
      (format (UInt8.ofFin i)).toNat by decide +kernel) tag.toFin high

private theorem rowFields (u : Registers) (x y : Nat)
    (num : y = tag.toNat/16-5 ∧ rv.byte (if y < 3 then rv.plus y 0 else rv.plus x 248) =
      (format tag).toNat)
    (f9 : u 9 = x) (f10 : u 10 = y) (f11 : u 11 = rv.plus y 0) (f12 : u 12 = 3) :
    adjusted u 10 = tag.toNat/16-5 ∧ rv.byte (adjusted u 11) = (format tag).toNat ∧
    adjusted u 19 = u 19 ∧ adjusted u 13 = u 13 ∧ adjusted u 2 = u 2 := by
  obtain ⟨i,j,k,l,m⟩ := adjustedRegs u
  rw [i,j,f9,f10,f11,f12]
  exact ⟨num.1,num.2,k,l,m⟩

private theorem rowValues (op : Alu) (w : Registers) :
    let x := op.right (w 9) 4
    let y := op.plus x (2^64-5)
    let t := rowRegs op w
    t 9 = x ∧ t 10 = y ∧ t 11 = op.plus y 0 ∧ t 12 = op.plus 0 3 ∧
    t 19 = w 19 ∧ t 13 = w 13 ∧ t 2 = w 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem decoded (n : Nat) (row : n = tag.toNat) (high : 80 ≤ tag.toNat) :
    let x := rv.right n 4
    let y := rv.plus x (2^64-5)
    y = tag.toNat/16-5 ∧ rv.byte (if y < 3 then rv.plus y 0 else rv.plus x 248) =
      (format tag).toNat := by
  subst n
  exact numeric tag high

theorem adjusted.fields (row : w 9 = tag.toNat) (high : 80 ≤ tag.toNat) :
    let t := adjusted (rowRegs rv w)
    t 10 = tag.toNat/16-5 ∧ rv.byte (t 11) = (format tag).toNat ∧ t 19 = w 19 ∧
      t 13 = w 13 ∧ t 2 = w 2 := by
  obtain ⟨i,j,k,l,m,n,o⟩ := rowValues rv w
  obtain ⟨a,b,c,d,e⟩ := rowFields (tag := tag) (rowRegs rv w) (rv.right (w 9) 4)
    (rv.plus (rv.right (w 9) 4) (2^64-5)) (decoded _ row high) i j k l
  exact ⟨a,b,c.trans m,d.trans n,e.trans o⟩

theorem ExecCode.selectRow (code : ExecCode (loadLinked text 0) start policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+574) w a)
    (room : w 2+112 < 2^64) (field : w 11 = sel.toNat) :
    ∃ n, Link.AtPC text domain s n (start+581) (adjusted (rowRegs rv w))
      (storeLE a 1 (w 2+16) sel.toNat) := by
  let t := rowRegs rv w
  have row : Link.AtPC text domain s (fuel+6) (if t 10 < t 12 then start+581 else start+580)
      t (storeLE a 1 (w 2+16) sel.toNat) := by
    apply hit.then_segment image (by decide)
    rw [code.row, show rv.plus (w 2) 16 = w 2+16 from Nat.mod_eq_of_lt (by omega),
      field, show rv.byte sel.toNat = sel.toNat from Nat.mod_eq_of_lt sel.toNat_lt]
    refine Link.Reaches.store rfl ?_
    dsimp only
    split <;> exact .tail _ _ _ _
  unfold adjusted
  split <;> rename_i h
  · rw [if_pos h] at row
    exact ⟨_,row⟩
  rw [if_neg h] at row
  exact ⟨_,row.then_tail image (by decide) (code.adjust rv _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Unary
