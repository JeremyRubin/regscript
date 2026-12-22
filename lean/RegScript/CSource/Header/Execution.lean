import RegScript.CSource.Header.Program

namespace RegScript.CSource.HeaderProgram

/-- The scan has already admitted an ordinary instruction. Pass the
extracted arguments to exactly one service. The policy arm first reads the kind byte. -/
def ordinary (h : UInt8) (policy : Nat → α) (base : Nat → Nat → α) : α :=
  let op := h.toNat >>> selected.dispatch.shift
  let dst := h.toNat &&& selected.dispatch.mask
  if selected.dispatch.isPolicy op then policy dst
  else
    let (family,dest) := selected.base.arguments op dst
    base family dest

def policyCall (k : UInt8) (dst : Nat) (other : UInt8 → Nat → α) : α :=
    let (kind,dest) := selected.policy.arguments k.toNat dst
    other kind.toUInt8 dest

theorem ordinary_eq (h : UInt8) (policy : Nat → α) (base : Nat → Nat → α) :
    ordinary h policy base =
      if h.toNat / 16 = 11 then policy (h.toNat % 16) else base (h.toNat / 16) (h.toNat % 16) := by
  have parts := Prod.mk.inj (HeaderDispatch.split_eq h)
  simp only [ordinary,selected_eq,program,HeaderOrdinary.base_args,HeaderDispatch.policy_eq,
    parts.1,parts.2,beq_iff_eq]

theorem policyCall_eq (k : UInt8) (dst : Nat) (other : UInt8 → Nat → α) :
    policyCall k dst other = other k dst := by
  simp [policyCall,selected_eq,program,HeaderOrdinary.policy_args]

end RegScript.CSource.HeaderProgram
