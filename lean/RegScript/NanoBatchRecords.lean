import RegScript.Nano.Program.ScheduleGrammar

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch ScheduleGrammar ScheduleToken

/-- A BATCH payload is one sequence of hot byte offsets. Each record's
arity gives exactly the number of following argument tokens. -/
inductive Records (arities : Bytes) (banks : Nat) : Bytes → Nat → List Arg → List Call → Prop where
  | done_ : Records arities banks [] 0 [] []
  | record {id rest argc args calls wire} :
    u32 wire=some (id,rest) → arities[id]?=some argc →
    Records arities banks rest argc.toNat args calls → Records arities banks wire 0 [] (⟨id,args⟩::calls)
  | argument {a rest k args calls wire} :
    readArg banks wire=some (a,rest) → rest <:+ wire → rest.length<wire.length → Records arities banks rest k args calls →
    Records arities banks wire (k+1) (a::args) calls

theorem Records.count {arities banks wire k args calls} (r : Records arities banks wire k args calls) :
    args.length=k := by induction r <;> simp_all

private theorem afterDigits {wire suffix : Bytes} {v : Nat} (read : u32 wire=some (v,suffix)) :
    wire.drop (wire.length-suffix.length)=suffix := by
  obtain ⟨pref,h⟩ := u32_suffix read
  rw [←h];simp

private theorem releaseRecords (arities : Bytes) (banks : Nat) (wire : Bytes) (left : UInt8) (args : List Arg) (calls : List Call)
    (parsed : result arities banks wire left=some (args,calls)) : Records arities banks wire left.toNat args calls := by
  cases hw : wire with
  | nil =>
    rw [hw,empty] at parsed
    split at parsed
    · cases parsed;simpa only [*] using (Records.done_ (arities:=arities) (banks:=banks))
    · contradiction
  | cons b bs =>
    rw [hw,cons] at parsed
    cases step : edge arities banks left.toNat (b::bs) with
    | none => rw [step] at parsed;contradiction
    | some e =>
      cases tail : result arities banks ((b::bs).drop e.used) e.remaining.toUInt8 with
      | none => rw [step,Option.bind_some,tail] at parsed;contradiction
      | some pair =>
        obtain ⟨xs,cs⟩ := pair
        obtain ⟨short,len,scale⟩ := bounds _ _ _ _ _ step
        have next := releaseRecords arities banks ((b::bs).drop e.used) e.remaining.toUInt8 xs cs tail
        simp only [step,Option.bind_some,tail,Option.map_some,Option.some.injEq] at parsed
        unfold edge parseWith at step
        by_cases fresh : left.toNat=0
        · rw [if_pos fresh] at step
          simp only [bind,Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq] at step
          obtain ⟨id,rest,read,argc,arity,rfl⟩ := step
          have num := (UlebWidth.width_eq read).1
          simp only [recEdge,event,Bool.false_eq_true,if_false,num,add,Prod.mk.injEq] at parsed
          obtain ⟨rfl,rfl⟩ := parsed
          simp only [recEdge,afterDigits read,UInt8.toNat_ofNat_of_lt' argc.toNat_lt] at next
          rw [fresh]
          exact .record read arity next
        · rw [if_neg fresh] at step
          have leftFit := left.toNat_lt
          by_cases mode : b.toNat≤banks
          · simp only [mode,guard,if_true,pure,bind,Option.bind_some] at step
            cases number : u32 bs with
            | none => rw [number] at step;contradiction
            | some pair =>
              obtain ⟨v,rest⟩ := pair
              rw [number,Option.bind_some] at step
              have num := (UlebWidth.width_eq number).1
              have drop := afterDigits number
              have small : left.toNat-1<256 := by omega
              have at_ (k : Nat) : (b::bs).drop (1+(bs.length-rest.length)+k)=rest.drop k := by
                rw [←List.drop_drop,Nat.add_comm 1,List.drop_succ_cons,drop]
              by_cases z : b=0
              · rw [if_pos z] at step
                by_cases ample : v≤520 ∧ v≤rest.length
                · simp [ample.1,ample.2] at step
                  subst e
                  simp only [argEdge,at_,UInt8.toNat_ofNat_of_lt' small] at next
                  simp only [argEdge,event,List.headD_cons,List.drop_succ_cons,List.drop_zero,num,z,if_true,drop,add,Prod.mk.injEq] at parsed
                  obtain ⟨rfl,rfl⟩ := parsed
                  have one : readArg banks (b::bs)=some (.literal (rest.take v),rest.drop v) := by
                    simp [readArg,z,number,guard,ample.1]
                    change (if v≤rest.length then some (rest.take v,rest.drop v) else none).bind _=_
                    rw [if_pos ample.2];rfl
                  rw [show left.toNat=(left.toNat-1)+1 by omega]
                  exact .argument one ((List.drop_suffix ..).trans ((u32_suffix number).trans (List.suffix_cons b bs))) (by simp;have := (u32_suffix number).length_le;omega) next
                · simp [ample,failure] at step
              · rw [if_neg z] at step
                cases step
                simp only [argEdge,at_,List.drop_zero,UInt8.toNat_ofNat_of_lt' small] at next
                simp only [argEdge,event,List.headD_cons,List.drop_succ_cons,List.drop_zero,num,z,if_false,add] at parsed
                obtain ⟨rfl,rfl⟩ := parsed
                have one : readArg banks (b::bs)=some (.fromBank (b.toNat-1) v,rest) := by simp [readArg,mode,guard,z,number]
                rw [show left.toNat=(left.toNat-1)+1 by omega]
                exact .argument one ((u32_suffix number).trans (List.suffix_cons b bs)) (by simp;exact Nat.lt_succ_of_le (u32_suffix number).length_le) next
          · simp [mode,guard,failure] at step
termination_by wire.length
decreasing_by simp_all only [List.length_drop,List.length_cons]; omega

theorem parsedRecords (arities : Bytes) (banks : Nat) (wire : Bytes) (calls : List Call)
    (parsed : records arities banks wire.length wire=some calls) : Records arities banks wire 0 [] calls := by
  rw [←start] at parsed
  cases r : result arities banks wire 0 with
  | none => rw [r] at parsed;contradiction
  | some pair =>
    obtain ⟨xs,cs⟩ := pair
    rw [r] at parsed;cases parsed
    have path := releaseRecords _ _ _ _ _ _ r
    have nothing : xs=[] := List.eq_nil_of_length_eq_zero path.count
    exact nothing ▸ path

end RegScript.NanoBase.WalkBatch
