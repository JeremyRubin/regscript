import RegScript.CSource.Physical.Consume
import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Value.SliceOutput

namespace RegScript.CSource.Physical
open VM ReleaseWords

namespace Slice
open SliceBuffer

variable {ctx : Invocation}

private structure Args where
  bytes : Bool
  start : Nat
  len : Nat
  width : UInt8

private def iteration (ord : Option Nat) (flags : UInt8) : ReleaseMachine.Op Nat :=
  if flags &&& ValueSlice.rules.indexed != 0 then liftM ord else pure 0

private def prepare (ord : Option Nat) (flags : UInt8) (size : Nat) : ReleaseMachine.Op Args := do
  let start ← ReleaseMachine.codeByte
  let len ← ReleaseMachine.codeByte
  let width ← ReleaseMachine.codeByte
  let iter ← iteration ord flags
  let pos := start.toNat + iter * len.toNat
  let bytes := ValueSlice.bytes flags
  guard (valid size bytes pos len.toNat width)
  ReleaseMachine.debit (ReleaseFieldOps.sliceCharge width)
  return ⟨bytes,pos,len.toNat,width⟩

private def beforeLoop (ord : Option Nat) (flags : UInt8) (size : Nat) :
    {r : Action ctx (prepare ord flags size) // Preserves r.run} := by
  unfold prepare
  apply readBind codeByte preserves_byte; intro start
  apply readBind codeByte preserves_byte; intro len
  apply readBind codeByte preserves_byte; intro width
  have step : {r : Action ctx (iteration ord flags) // Preserves r.run} := by
    unfold iteration
    by_cases indexed : (flags &&& ValueSlice.rules.indexed != 0) = true
    · rw [if_pos indexed]
      exact ⟨liftAction _,preserves_lift _⟩
    · rw [if_neg indexed]
      exact ⟨pureAction _,preserves_pure _⟩
  apply readBind step.val step.property; intro iter
  apply readBind (guardAction _) (preserves_guard _); intro _
  apply readBind (debit _) (preserves_debit _); intro _
  exact ⟨pureAction _,preserves_pure _⟩

private def finish (dst : Nat) (v : Bytes) (a : Args) : ReleaseMachine.Op Unit := do
  let out ← liftM (output v (List.replicate 255 0) a.bytes a.start a.len a.width)
  ReleaseMachine.write dst out

private def checked (ord : Option Nat) (flags : UInt8) (dst : Nat) (v : Bytes) :
    ReleaseMachine.Op Unit := do
  let start ← ReleaseMachine.codeByte
  let len ← ReleaseMachine.codeByte
  let width ← ReleaseMachine.codeByte
  let iter ← iteration ord flags
  let result ← liftM (ReleaseMachine.sliceOut true v (ValueSlice.bytes flags)
    (start.toNat + iter * len.toNat) len.toNat width.toNat)
  ReleaseMachine.debit (ReleaseFieldOps.sliceCharge width)
  ReleaseMachine.write dst result

theorem checked_eq (ord : Option Nat) (flags : UInt8) (dst : Nat) (v : Bytes) :
    checked ord flags dst v = (prepare ord flags v.length >>= finish dst v) := by
  unfold checked prepare
  simp only [bind_assoc,pure_bind]
  apply bind_same; intro start
  apply bind_same; intro len
  apply bind_same; intro width
  apply bind_same; intro iter
  simp only [finish,output_eq v (List.replicate 255 0) _ _ _ _ List.length_replicate]
  by_cases ok : valid v.length (ValueSlice.bytes flags) (start.toNat + iter * len.toNat)
      len.toNat width <;> unfold valid at ok <;>
    simp only [ReleaseMachine.sliceOut,valid,← Nat.add_mul,guard,ok,true_and,↓reduceIte] <;> rfl

def action (ord : Option Nat) (flags : UInt8) (dst : Nat) :
    Action ctx (ReleaseMachine.source ord (flags &&& ValueSlice.rules.selector) >>=
      checked ord flags dst) := by
  let sel := flags &&& ValueSlice.rules.selector
  have bounded : Bounded (source (ctx := ctx) ord sel) := by
    intro m t v hit
    have read := (source ord sel).correct m
    rw [hit,Option.map_some] at read
    exact source_value_size _ read.symm
  exact (select ord sel).consume (finish := finish dst) bounded (beforeLoop ord flags)
    (fun _ _ => bindAction (liftAction _) fun _ => write dst _) (fun v _ => checked_eq ord flags dst v)

def operation (ord : Option Nat) (dst : Nat) : ReleaseMachine.Op Unit := do
  let flags ← ReleaseMachine.codeByte
  let v ← ReleaseMachine.source ord (flags &&& ValueSlice.rules.selector)
  checked ord flags dst v

theorem operation_eq (ord : Option Nat) (dst : Nat) :
    operation ord dst = ReleaseMachine.slice true ord dst := by
  unfold operation checked iteration ReleaseMachine.slice
  normalizeOpcode
  apply bind_same; intro flags
  apply bind_same; intro v
  apply bind_same; intro start
  apply bind_same; intro len
  apply bind_same; intro width
  split <;> rfl

end Slice

def slice (ord : Option Nat) (dst : Nat) : Action ctx (ReleaseMachine.slice true ord dst) := by
  rw [← Slice.operation_eq]
  exact bindAction codeByte fun flags => Slice.action ord flags dst

end RegScript.CSource.Physical
