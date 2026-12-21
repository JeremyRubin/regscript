import RegScript.Nano.Values.WordFields

set_option maxRecDepth 4096
namespace RegScript.NanoBase.WalkPayload
open RegScript.VM ReleaseMachine

set_option linter.unusedSimpArgs false in
theorem numberSource (compact : Bool) (host : Host) (os : List Nat) (off : Nat) (h : UInt8) (st : State)
    (group : h.toNat/16=11) :
    ordinary host os off h [if compact then 43 else 42] st=numberResult compact (h.toNat%16) st := by
  let dst := h.toNat%16
  have route : execute host os off h=policy host os off dst := by
    unfold execute
    change (if h.toNat / 16 = 11 then _ else _) = _
    rw [if_pos group]
  rw [ordinary,route]
  cases compact with
  | false =>
    change framed (ReleaseWords.boundary (effects os.head?) 42 dst) [] st=numberResult false dst st
    unfold numberResult numberField framed ReleaseWords.boundary
    have span : min 4 st.stream.length=4 ↔ 4≤st.stream.length := by omega
    by_cases room : 4≤st.stream.length <;> by_cases balance : 1≤st.remaining
    all_goals simp only [span,room,balance,guard,WalkMeter.chargeState,WalkMeter.paid,debit,takeStream,effects,
      Wire.span,List.length_take,Bool.false_eq_true,if_false,true_and,false_and,↓reduceIte,pure,failure,StateT.run,
      StateT.pure,StateT.bind,bind,Nat.add_zero,Nat.zero_add,Option.bind_some,Option.bind_none,List.isEmpty_nil,failure,frameResult,unsignedReverse]
  | true =>
    change framed (ReleaseWords.boundary (effects os.head?) 43 dst) [] st=numberResult true dst st
    unfold numberResult numberField framed ReleaseWords.boundary
    simp only [if_true,effects,compactStream,StateT.run,StateT.bind,bind,pure]
    cases parsed : readCompact st.stream with
    | none => rfl
    | some pair =>
      obtain ⟨n,rest⟩ := pair
      have bound := (compactBounds st.stream rest n parsed).1
      have narrow : n.toUInt64.toNat=n := UInt64.toNat_ofNat_of_lt' bound
      have cmp_ : (n.toUInt64≤4294967295)=(n≤4294967295) := by
        apply propext;rw [UInt64.le_iff_toNat_le,narrow];rfl
      obtain ⟨short,_,cost,suffix,room,live⟩ := compactLayout _ _ _ parsed
      let used := st.stream.length-rest.length
      have take : 1+(used-1)=used := by dsimp [used];omega
      by_cases tiny : n≤252
      · have one := (short tiny).1
        have after : st.stream.drop 1=rest := one ▸ suffix
        by_cases balance : 1≤st.remaining
        all_goals simp only [Option.bind_some,cmp_,show n≤4294967295 by omega,tiny,if_true,narrow,guard,
          WalkMeter.chargeState,WalkMeter.paid,debit,balance,↓reduceIte,pure,StateT.pure,StateT.bind,bind,
          Nat.zero_add,Nat.add_zero,Option.bind_none,List.isEmpty_nil,failure,frameResult,after]
      · have top : (used=9)=(¬n≤4294967295) := by apply propext;omega
        change st.stream.drop used=rest at suffix
        by_cases high : n≤4294967295 <;> by_cases balance : (if n≤4294967295 then 1 else 2)≤st.remaining
        all_goals simp only [high,↓reduceIte] at balance
        all_goals simp only [Option.bind_some,cmp_,high,tiny,if_true,if_false,narrow,guard,WalkMeter.chargeState,
          WalkMeter.paid,debit,show st.stream.length-rest.length=used from rfl,top,not_true_eq_false,not_false_eq_true,
          balance,↓reduceIte,pure,StateT.pure,StateT.bind,bind, Nat.add_zero,Option.bind_none,List.isEmpty_nil,failure,frameResult,take,suffix]

end RegScript.NanoBase.WalkPayload
