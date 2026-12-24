import RegScript.CSource.Memory.Bounds
import RegScript.CSource.Physical.Segments

namespace RegScript.CSource.MemoryServices
open VM ReleaseMachine

private theorem seq {a : Op α} {k : α → Op β} {s t : State} {v : β}
    (ok : (a >>= k) s = some (v,t)) : ∃ x u, a s = some (x,u) ∧ k x u = some (v,t) := by
  change ((a s).bind fun p => k p.1 p.2) = _ at ok
  obtain ⟨⟨x,u⟩,h,q⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨x,u,h,q⟩

private theorem paid {n : Nat} {s t : State} {x : Unit} (ok : debit n s = some (x,t)) :
    s.remaining = t.remaining + n ∧ s.code = t.code := by
  unfold debit at ok
  split at ok
  · cases ok
    exact ⟨by dsimp; omega,rfl⟩
  · contradiction

private theorem found {id : Nat} {s t : State} {b : Bank} (ok : bank id s = some (b,t)) : t = s := by
  unfold bank at ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  cases h
  rfl

private theorem bank_cost {id age : Nat} {s t : State} {v : Bytes}
    (ok : peek id age s = some (v,t)) :
    s.code = t.code ∧ s.remaining = t.remaining := by
  unfold peek at ok
  obtain ⟨b,z,h,lifted⟩ := seq ok
  have same := found h
  subst z
  cases looked : BankStorage.peek b.values age with
  | none => rw [looked] at lifted; cases lifted
  | some value =>
    rw [looked] at lifted
    cases lifted
    exact ⟨rfl,rfl⟩

private theorem source_cost {ord : Option Nat} {sel : UInt8} {s t : State} {v : Bytes}
    (ok : ReleaseMachine.source ord sel s = some (v,t)) :
    s.code = t.code ∧ s.remaining = t.remaining := by
  unfold ReleaseMachine.source at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact ⟨rfl,rfl⟩
  split at ok
  · cases ok
    exact ⟨rfl,rfl⟩
  split at ok
  · cases ok
    exact ⟨rfl,rfl⟩
  split at ok
  · cases ord with
    | none => cases ok
    | some => cases ok; exact ⟨rfl,rfl⟩
  obtain ⟨_,_,valid,rest⟩ := seq ok
  unfold guard at valid
  split at valid
  · rename_i good
    cases valid
    split at rest
    · exact bank_cost rest
    obtain ⟨i,u,lifted,rest⟩ := seq rest
    cases ord with
    | none => cases lifted
    | some =>
      cases lifted
      obtain ⟨_,z,selected,final⟩ := seq rest
      have same := found selected
      subst z
      obtain ⟨_,_,inRange,read⟩ := seq final
      unfold guard at inRange
      split at inRange <;> cases inRange
      exact bank_cost read
  · cases valid

def spanCount (sel : UInt8) : Nat :=
  if 128 ≤ sel.toNat ∧ sel.toNat < 192 then sel.toNat - 127 else 1

private theorem added {ord : Option Nat} {sel : UInt8} {parts out : List Bytes} {s t : State}
    (ok : append ord parts sel s = some (out,t)) :
    ∃ vs, out = parts ++ vs ∧ vs.length = spanCount sel ∧ s.code = t.code ∧
      s.remaining = t.remaining := by
  rw [append_eq] at ok
  unfold appendSegment at ok
  dsimp only at ok
  split at ok
  · rename_i plural
    obtain ⟨b,u,selected,rest⟩ := seq ok
    have same := found selected
    subst u
    obtain ⟨_,_,room,update⟩ := seq rest
    unfold guard at room
    split at room
    · rename_i fits
      cases room
      cases update
      refine ⟨_,rfl,?_,rfl,rfl⟩
      · rw [List.length_drop,Nat.sub_sub_self fits.1,spanCount,if_pos plural]
    · cases room
  · rename_i single
    obtain ⟨_,_,room,read⟩ := seq ok
    unfold guard at room
    split at room
    · cases room
      obtain ⟨v,_,got,last⟩ := seq read
      cases last
      exact ⟨[v],rfl,by simp [spanCount,single],source_cost got⟩
    · cases room

private theorem next_byte {s t : State} {sel : UInt8}
    (ok : ReleaseReaders.codeByte s = some (sel,t)) :
    s.code = sel :: t.code ∧ s.remaining = t.remaining := by
  rw [ReleaseReaders.codeByte_eq] at ok
  cases head : s.code with
  | nil => simp [codeByte,head] at ok
  | cons b bs =>
    simp [codeByte,head] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨rfl,rfl⟩

private theorem consumed {ord : Option Nat} {iterations : List Nat}
    {parts out : List Bytes} {s t : State}
    (ok : collect ord iterations parts s = some (out,t)) :
    ∃ selectors vs, s.code = selectors ++ t.code ∧ selectors.length = iterations.length ∧
      out = parts ++ vs ∧ vs.length = (selectors.map spanCount).sum ∧
      s.remaining = t.remaining := by
  induction iterations generalizing s parts with
  | nil =>
    cases ok
    exact ⟨[],[],rfl,rfl,(List.append_nil _).symm,rfl,rfl⟩
  | cons i is ih =>
    rw [collect,List.foldlM_cons] at ok
    obtain ⟨mid,u,step,later⟩ := seq ok
    obtain ⟨sel,_,read,add⟩ := seq step
    obtain ⟨bytes,funds⟩ := next_byte read
    obtain ⟨group,rfl,width,unread,fee⟩ := added add
    obtain ⟨sels,vs,tail,count,result,size,cost⟩ := ih later
    refine ⟨sel::sels,group ++ vs,?_,by simp [count],by rw [result,List.append_assoc],?_,?_⟩
    · rw [bytes,unread,tail]; rfl
    · simp [width,size]
    · rw [funds,fee,cost]

/-- Selectors and expanded spans are metered by count. Borrowed
bank values do not incur a length-dependent payload debit. -/
def accounts (s t : State) (vs : List Bytes) : Prop :=
  ∃ (n : UInt8) (sels : List UInt8), s.code = n :: (sels ++ t.code) ∧
    sels.length = n.toNat ∧ n.toNat ≤ vs.length ∧ vs.length ≤ 64 ∧
    vs.length = (sels.map spanCount).sum ∧
    s.remaining = t.remaining + units n.toNat + units vs.length

theorem consumption {ord : Option Nat} {s t : State} {vs : List Bytes}
    (ok : segments ord s = some (vs,t)) : accounts s t vs := by
  rw [segments_loop] at ok
  obtain ⟨n,u,read,rest⟩ := seq ok
  rw [segmentList_loop] at rest
  obtain ⟨head,same⟩ := next_byte read
  obtain ⟨_,_,valid,loop⟩ := seq rest
  unfold guard at valid
  split at valid
  · cases valid
    obtain ⟨_,_,initial,body⟩ := seq loop
    obtain ⟨_,_,run,finish⟩ := seq body
    obtain ⟨_,_,last,result⟩ := seq finish
    cases result
    obtain ⟨sels,parts,wire,count,values,size,cost⟩ := consumed run
    rw [List.nil_append] at values
    subst parts
    obtain ⟨lo,hi,_⟩ := prefix_safe run
    have unit (k : Nat) : RestrictedC.unitsProgram.eval k segmentCode.unit = units k := by
      rw [segment_code]
      rfl
    rw [unit] at initial last
    obtain ⟨firstFee,firstCode⟩ := paid initial
    obtain ⟨lastFee,lastCode⟩ := paid last
    exact ⟨n,sels,by rw [head,firstCode,wire,lastCode],by simpa using count,lo,hi,size,by omega⟩
  · cases valid

theorem physical_consumption {ctx : Physical.Invocation} {ord : Option Nat}
    {m m' : Physical.Machine ctx} {vs : List Bytes}
    (ok : (Physical.segments ord).run m = some (vs,m')) :
    accounts (Physical.view m) (Physical.view m') vs := by
  apply consumption (ord := ord)
  rw [segments_eq,← (Physical.segments ord).correct m,ok]
  rfl

end RegScript.CSource.MemoryServices
