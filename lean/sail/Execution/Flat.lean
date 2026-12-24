import SailSlice

/-! A flat, single-hart memory interface for the generated LOAD and STORE
handlers. Use Sail's own base-register read, 64-bit address arithmetic
and sequential RAM. This interface omits translation and permissions. -/
namespace LeanRV64D.Functions.Flat

open LeanRV64D.Defs Sail Sail.ConcurrencyInterfaceV1

noncomputable section

def vmem_read (rs : regidx) (offset : BitVec 64) (width : Nat)
    (_access : MemoryAccessType mem_payload) (_aq _rl _res : Bool) :
    SailM (Result (BitVec (8 * width)) ExecutionResult) := do
  let addr := (← rX_bits rs) + offset
  let (value, _) ← PreSail.readBytes width addr.toNat
  pure (.Ok value)

def vmem_write (rs : regidx) (offset : BitVec 64) (width : Nat) (value : BitVec (8 * width))
    (_access : MemoryAccessType mem_payload) (_aq _rl _res : Bool) :
    SailM (Result Bool ExecutionResult) := do
  let addr := (← rX_bits rs) + offset
  let ok ← PreSail.writeBytes addr.toNat value
  pure (.Ok ok)

end

end LeanRV64D.Functions.Flat
