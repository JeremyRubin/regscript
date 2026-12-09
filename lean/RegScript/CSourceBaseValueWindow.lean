import RegScript.CSourceBaseValueJoinBits
import RegScript.CSourceBaseValueSlice

namespace RegScript.CSource.BaseValue
open VM MixedExec

private theorem byte_len {r k : Reader} {mem : Bytes} {b : UInt8}
    (read : Reader.byte? mem r = some (b,k)) : k.len = r.len := by
  unfold Reader.byte? Reader.load at read
  split at read
  · contradiction
  · simp only [bind, Option.bind_eq_some_iff] at read
    obtain ⟨_, ⟨base, _, x, _, h⟩, h'⟩ := read
    cases h; cases h'; rfl

private theorem operand_len {f : Operand.Fetch σ} {e : Env σ} {s : State σ} {ord : Option UInt8}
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

private theorem put_len {e : Env σ} {s next : State σ} {r : Reader} {dst : Nat} {bs : Bytes}
    (done : put e s r dst bs = some next) : next.code.len = r.len := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done
  rfl

private theorem writeUint_len {e : Env σ} {s next : State σ} {r : Reader} {dst : Nat}
    {v : UInt64} {w : UInt8} (done : writeUint e s r dst v w = some next) :
    next.code.len = r.len := by
  simp only [writeUint, bind, Option.bind_eq_some_iff] at done
  obtain ⟨_, _, _, _, written⟩ := done
  exact put_len written

theorem sumAbs_len {f : Operand.Fetch σ} {e : Env σ} {s next : State σ} {ord : Option UInt8}
    {dst : Nat} (done : sumAbs f e s ord dst = some next) : next.code.len = s.code.len := by
  simp only [sumAbs, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨_, _, v, _, _, pivot, _, _, w, _, _, _, _, written⟩ := done
  exact (writeUint_len written).trans ((byte_len w).trans ((byte_len pivot).trans (operand_len v)))

theorem joinBits_len {f : Operand.Fetch σ} {e : Env σ} {s next : State σ} {ord : Option UInt8}
    {dst : Nat} (done : joinBits f e s ord dst = some next) : next.code.len = s.code.len := by
  simp only [joinBits, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨_, _, a, _, _, b, _, _, _, _, shift, _, _, w, _, _, written⟩ := done
  exact (writeUint_len written).trans ((byte_len w).trans ((byte_len shift).trans
    ((operand_len b).trans (operand_len a))))

theorem digits_len {f : Operand.Fetch σ} {e : Env σ} {s next : State σ} {ord : Option UInt8}
    {dst : Nat} (done : digits f e s ord dst = some next) : next.code.len = s.code.len := by
  simp only [digits, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨_, _, v, _, _, off, _, _, w, _, _, count, _, _, _, _, written⟩ := done
  exact (put_len written).trans ((byte_len count).trans ((byte_len w).trans
    ((byte_len off).trans (operand_len v))))

theorem slice_len {e : Env σ} {s next : State σ} {ord : Option UInt8} {dst : Nat}
    (done : slice e s ord dst = some next) : next.code.len = s.code.len := by
  simp only [slice, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨_, _, f, _, _, _, _, start, _, _, size, _, _, width, _, _, _, _, _, _, _, _, written⟩ := done
  exact (put_len written).trans ((byte_len width).trans ((byte_len size).trans
    ((byte_len start).trans (byte_len f))))

end RegScript.CSource.BaseValue
