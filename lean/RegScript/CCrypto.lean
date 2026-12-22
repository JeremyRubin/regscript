import RegScript.Execute

namespace RegScript.VM.CCrypto

/-- Digest IDs at the C callback boundary. 3 means there is no preliminary
hash. Every decoded policy hash has a final digest. -/
@[export regscript_hash_pre]
def preliminary (op : UInt8) : UInt8 := if op = 0x0e || op = 0x0f then 0 else 3

@[export regscript_hash_last]
def last (op : UInt8) : UInt8 := if op = 0x0e then 0 else if op = 0x0d then 1 else 2

private def inputBlocks (length : UInt16) : UInt32 := (length.toUInt32 + 72) / 64

@[export regscript_hash_blocks]
def hashBlocks (op : UInt8) (length : UInt16) : UInt32 :=
  inputBlocks length + (if preliminary op = 0 then 1 else 0)

@[export regscript_hash_cost]
def hashCost (op : UInt8) (length : UInt16) : UInt32 :=
  let blocks := inputBlocks length
  1 + blocks + (if preliminary op = 0 then 2 else 0) +
    (if op = 0x0c then (blocks + 3) / 4 else if op = 0x0f then 1 else 0)

private def digest (ctx : Context) (id : UInt8) (value : Bytes) : Option Bytes := do
  let output := if id = 0 then ctx.sha256 value else if id = 1 then ctx.sha1 value else ctx.ripemd160 value
  guard (output.length == (if id = 0 then 32 else 20))
  return output

def policyDigest (ctx : Context) (op : UInt8) (value : Bytes) : Option Bytes := do
  let inner ← if preliminary op = 3 then some value else digest ctx (preliminary op) value
  digest ctx (last op) inner

private theorem hashCost_nat (op : UInt8) (len : UInt16)
    (kind : op = 0x0c ∨ op = 0x0d ∨ op = 0x0e ∨ op = 0x0f) :
    (hashCost op len).toNat = policyHashWork op len.toNat := by
  have n := len.toNat_lt
  rcases kind with rfl | rfl | rfl | rfl <;>
    simp [hashCost, inputBlocks, policyHashWork, preliminary, UInt32.toNat_add, UInt32.toNat_div] <;> omega

/-- The byte operand is resolved once and the digest callbacks and extra work
are exactly the exported plan. The caller has paid the dispatch charge. -/
theorem policyHash_correct (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (op sel : UInt8) (st : Machine) (value : Bytes) (len : UInt16)
    (kind : op = 0x0c ∨ op = 0x0d ∨ op = 0x0e ∨ op = 0x0f)
    (operand : st.source frame.ordinals.head? sel = some value)
    (length : value.length = len.toNat) :
    policy ctx frame offset dst [op,sel] st = (do
      let paid ← st.debit (hashCost op len).toNat
      paid.write dst (← policyDigest ctx op value)) := by
  rw [hashCost_nat op len kind]
  rcases kind with rfl | rfl | rfl | rfl <;>
    simp [policy, operand, length, policyDigest, preliminary, last,
      hashValue, digest]

@[export regscript_sighash_slot]
def sighashSlot (flag : UInt8) : UInt8 :=
  if flag ≤ 3 then flag else if 0x81 ≤ flag && flag ≤ 0x83 then flag - 0x81 + 4 else 7

theorem sighashSlot_valid (flag : UInt8) :
    [0,1,2,3,0x81,0x82,0x83].contains flag = decide (sighashSlot flag < 7) := by
  have table : ∀ i : Fin 256, [0,1,2,3,0x81,0x82,0x83].contains (UInt8.ofNat i.val) =
      decide (sighashSlot (UInt8.ofNat i.val) < 7) := by decide +kernel
  simpa only [UInt8.ofNat_toNat] using table ⟨flag.toNat, flag.toNat_lt⟩

theorem sighash_correct (ctx : Context) (offset : Nat) (iter : Option Nat) (header operand : UInt8) (st : Machine)
    (family : header.toNat / 16 = 13) :
    base ctx offset iter header [operand] st = (do
      let flag ← hashType st operand
      guard (sighashSlot flag < 7)
      let paid ← st.debit 25
      let value ← ctx.sighash (codePosition offset operand) flag
      guard (value.length == 32)
      paid.write (header.toNat % 16) value) := by
  simp only [base, family, sighashSlot_valid, decide_eq_true_eq]

end RegScript.VM.CCrypto
