import RegScript.Nano.Operand.Source

namespace RegScript.NanoBase.OperandFrame

abbrev TransferWidth := Width+64

def selected (p : Inputs n cells) (f : Frame n) :=
  (selector p (number f p.selector)).eval f

def materialize (f : Frame n) (q : Transfer n) : Frame TransferWidth :=
  fun i => (transfer q i).read f

/-- Each read snapshots its value and its debit into a distinct transfer
area. Both selectors see the original registers and bank occupancy, even
when the eventual destination aliases either source. -/
def pair (left right : Inputs n cells) (src : Layout n m)
    (first second : Layout TransferWidth m) : Body m :=
  .seq (source left src first) (source right src second)

private theorem unrelated (src : Layout n m) (dst : Layout k m)
    (apart : ∀ i, dst.localPin (src.pin i) = none) (f : Frame m) (v : Frame k) :
    src.get (dst.put f v) = src.get f := by funext i; simp [Layout.get,Layout.put,apart]

theorem pair_eq (left right : Inputs n cells) (src : Layout n m)
    (first second : Layout TransferWidth m) (f : Frame m)
    (hl : ∀ i, first.localPin (src.pin i) = none) (hr : ∀ i, second.localPin (src.pin i) = none) :
    run (pair left right src first second) f =
      (do let s := src.get f
          let x ← selected left s
          let y ← selected right s
          return second.put (first.put f (materialize s x)) (materialize s y)) := by
  rw [pair,run,source_eq left src first f hl]
  cases hx : selected left (src.get f) with
  | none =>
    change _ = none at hx
    simp only [selected] at hx
    simp [hx,selected]
  | some x =>
    simp only [selected] at hx
    simp only [hx,Option.map_some,Option.bind_some,selected,bind]
    rw [source_eq right src second _ hr,unrelated src first hl]
    cases (selector right (number (src.get f) right.selector)).eval (src.get f) <;> rfl

theorem transfer_row (s : Frame n) (q : Transfer n) :
    (fun i : Fin Width => materialize s q ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..)⟩) =
      fun j => (q.1 j).read s := by
  funext i; simp only [materialize,transfer,i.isLt,dif_pos]

theorem transfer_charge (s : Frame n) (q : Transfer n) (j : Fin 64) :
    materialize s q ⟨Width+j.val,Nat.add_lt_add_left j.isLt Width⟩ = q.2.toNat.testBit j.val := by
  simp [materialize,transfer,show ¬Width+j.val < Width by omega,Source.read]

end RegScript.NanoBase.OperandFrame
