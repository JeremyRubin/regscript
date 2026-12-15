import RegScript.NanoWalkFields
import RegScript.NanoBatchAge

namespace RegScript.NanoBase.WalkSum
open OperandFrame ControlBranch Std.Tactic.BVDecide

private def minus (x y : BVExpr w) := BVExpr.bin (.bin x .add (.un .not y)) .add (.const 1)
private def expression : BVExpr 16 :=
  let packet : BVExpr 32 := .var 0
  let x : BVExpr 9 := .append (.const 0#1) (.extract 16 8 packet) rfl
  let pivot : BVExpr 9 := .append (.const 0#1) (.extract 24 8 packet) rfl
  let d := minus x pivot
  let mag := HeaderFacts.select (.extract 8 1 d) (minus pivot x) d
  .bin (.extract 0 16 packet) .add (.extract 0 16 mag)

private def expected (v : BitVec 32) :=
  let x := v.extractLsb' 16 8
  let p := v.extractLsb' 24 8
  v.extractLsb' 0 16 + (if x<p then p-x else x-p).setWidth 16

theorem step_eq (v : BitVec 32) : expression.eval (.leaf ⟨v⟩) = expected v := by
  simp only [expression,minus,expected,HeaderFacts.select_eq,CompiledMerkle.flag,
    BVExpr.eval_bin,BVExpr.eval_un,BVExpr.eval_append,BVExpr.eval_extract,BVExpr.eval_const,BVBinOp.eval_add,BVUnOp.eval_not]
  rw [show (BVExpr.var (w:=32) 0).eval (.leaf ⟨v⟩)=v from rfl]
  bv_decide

abbrev width := 32+(Circuit.wordProgram expression).size
private def packet (work : Layout width m) := work.inside (Product.left 32 (Circuit.wordProgram expression).size)
private def gates (work : Layout width m) := work.inside (Product.right 32 (Circuit.wordProgram expression).size)
private def sum (work : Layout width m) := (packet work).inside (Layout.slice 0 (by decide) : Layout 16 32)
private def value (work : Layout width m) := (packet work).inside (Layout.slice 16 (by decide) : Layout 8 32)
private def pivot (work : Layout width m) := (packet work).inside (Layout.slice 24 (by decide) : Layout 8 32)

private def step (work : Layout width m) := PinnedWord.body id expression (packet work) (gates work) (sum work)

private def finish (st : Layout (StoreFrame.size bs cs) m) (row : Layout Width m) (work : Layout width m)
    (short : 8≤bs) (dst size : Nat) : Plan m :=
  let data := fun byte pin =>
    let bit := 8*(size-1-byte)+pin
    if h : bit<16 then (Source.pin ⟨bit,h⟩ : Source 16) else .literal false
  let publish := (Plan.action ((sum work).load row (WalkFields.row size data) (List.finRange Width))).seq
    (WalkValue.write st row (by omega) dst)
  if size=0 then WalkValue.fail else if size=1 then
    .word (fun i : Fin 8 => (sum work).pin ⟨8+i.val,by have := i.isLt; omega⟩) 0 (fun _ => publish)
  else publish

def plan (src : Layout n m) (wire : UlebSelect.BytePins n) (st : Layout (StoreFrame.size bs cs) m)
    (row : Layout Width m) (work : Layout width m) (short : 8≤bs) (fee : Nat → Body m)
    (h : UInt8) (pc len : Nat) : Plan m :=
  if len=4 then .word (src.pin ∘ wire (pc+1)) 255 fun tag =>
    WalkValue.source st row short fee tag (.word (rowSize row.pin) 64 fun size =>
      .word (src.pin ∘ wire (pc+3)) 8 fun out =>
        let next := finish st row work short (h.toNat%16) out
        let op := step work
        let one := fun i tail =>
          let pins := fun k : Fin 8 => if fits : 11+8*i+k.val<Width then
            (Source.pin ⟨11+8*i+k.val,fits⟩ : Source Width) else .literal false
          (Plan.action ((row.load (value work) pins (List.finRange 8)).seq op)).seq tail
        (Plan.action ((fee size).seq ((WalkBank.setWord (sum work) 0).seq
          (src.load (pivot work) (fun j => .pin (wire (pc+2) j)) (List.finRange 8))))).seq
          ((List.range size).foldr one next))
  else WalkValue.fail

end RegScript.NanoBase.WalkSum
