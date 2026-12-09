import RegScript.CSourceBaseValue

namespace RegScript.CSource.BaseValue
open VM MixedExec

theorem byte_len {r k : Reader} {mem : Bytes} {b : UInt8}
    (read : Reader.byte? mem r = some (b,k)) : k.len = r.len := by
  unfold Reader.byte? Reader.load at read
  split at read
  · contradiction
  · simp only [bind, Option.bind_eq_some_iff] at read
    obtain ⟨_, ⟨base, _, x, _, h⟩, h'⟩ := read
    cases h; cases h'; rfl

theorem operand_len {f : Operand.Fetch σ} {e : Env σ} {s : State σ} {ord : Option UInt8}
    {r k : Reader} {bs : Bytes} (read : operand f e s ord r = some (bs,k)) : k.len = r.len := by
  unfold operand Operand.call at read
  cases eq : Reader.byte? e.program r with
  | none => simp [eq] at read
  | some pair =>
    rcases pair with ⟨b,k'⟩
    simp only [eq, Option.map_eq_some_iff] at read
    obtain ⟨_, _, eq'⟩ := read
    cases eq'
    exact byte_len eq

theorem put_len {e : Env σ} {s next : State σ} {r : Reader} {dst : Nat} {bs : Bytes}
    (done : put e s r dst bs = some next) : next.code.len = r.len := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done
  rfl

theorem pay_code {s next : State σ} {cost : Nat} (paid : pay s cost = some next) :
    next.code = s.code := by
  simp only [pay, bind, Option.bind_eq_some_iff, Prod.exists] at paid
  obtain ⟨_, _, _, _, _, eq⟩ := paid
  cases eq; rfl

end RegScript.CSource.BaseValue
