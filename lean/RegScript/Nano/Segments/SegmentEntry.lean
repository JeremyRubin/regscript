import RegScript.Nano.Segments.SegmentSource

namespace RegScript.NanoBase.WalkSegments
open ReleaseMachine

def limited (ord : Option Nat) (cap : Nat) (st : State) : Option (List Bytes × State) :=
  (ReleaseMachine.segments ord st).bind fun q => if q.1.flatten.length≤cap then some q else none

theorem limited_read (ord : Option Nat) (cap : Nat) (st : State) (count : UInt8) (tags : Bytes)
    (code : st.code=count::tags) (valid : count.toNat≤64) :
    limited ord cap st=(debit (VM.units count.toNat) {st with code:=tags}).bind fun charged =>
      (bounded ord cap count.toNat [] charged.2).bind fun q =>
        (debit (VM.units q.1.length) q.2).map fun paid => (q.1,paid.2) := by
  have head : codeByte st=some (count,{st with code:=tags}) := by simp [codeByte,code]
  simp only [limited,segments_read,bind,StateT.bind,head,Option.bind_some,guard,if_pos valid,pure,StateT.pure,Option.bind_assoc]
  apply congrArg (Option.bind _)
  funext charged
  cases read : readParts ord count.toNat [] charged.2 with
  | none => simp [bounded,read]
  | some pair =>
    rcases pair with ⟨ps,t⟩
    by_cases fit : ps.flatten.length≤cap
    · simp only [bounded,read,bind,Option.bind_some,guard,if_pos fit,pure]
      cases debit (VM.units ps.length) t <;>rfl
    · simp only [bounded,read,bind,Option.bind_some,guard,if_neg fit,pure]
      cases debit (VM.units ps.length) t <;>rfl

end RegScript.NanoBase.WalkSegments
