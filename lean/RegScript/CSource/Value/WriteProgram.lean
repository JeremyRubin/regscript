import RegScript.CSource.Value.WriteLoop
import RegScript.CSource.Value.Write
import RegScript.CSource.Dispatch.Switch
import RegScript.CSource.Value.Parser
import RegScript.CSource.Hash.Parser

namespace RegScript.CSource.WordStore
open RestrictedC.Verifier Clang BaseValue

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem programs :
    Clang.read Value.importedWriteUint = Dispatch.lookup "write_uint" ∧
    Clang.read Hash.importedPutBe = Dispatch.lookup "put_be" :=
  ⟨Release.value_read _ (List.getElem_mem (l := Release.value) (n := 2) (by decide)),
   Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 4) (by decide))⟩

theorem put_be (w : Nat) (v : UInt64) (buf : Bytes) (enough : w ≤ buf.length) :
    (Clang.read Hash.importedPutBe).bind (address w v buf) =
      some (VM.bigEndian v.toNat w ++ buf.drop w) := by
  rw [programs.2]
  change (do return (← fill 8 w v buf).2) = _
  rw [fill_eq w v buf enough,(uintLoop_eq w v).2]
  rfl

private theorem checked_body (little : Bool) (v : UInt64) (w : UInt8) (buf : Bytes) :
    (Dispatch.lookup "write_uint").bind (checked little v w buf) =
    (do
      if w.toNat == 0 || w.toNat > 8 then return none
      let (rest,written) ← (if little then fillLeft else fill) 8 w.toNat v buf
      if rest != 0 then return none
      let bytes ← (do
        guard (w.toNat ≤ written.length)
        return written.take w.toNat)
      return some bytes) := by
  rfl

/-- The full prefix is initialized on a call. A bad width or a
nonzero remainder suppresses the call without a stuck evaluation. -/
theorem write_uint (little : Bool) (v : UInt64) (w : UInt8) (buf : Bytes) (size : buf.length = 8) :
    (Clang.read Value.importedWriteUint).bind (checked little v w buf) =
      some (WordWrite.writer.run little v w) := by
  rw [programs.1,checked_body,WordWrite.shared,Value.WriteSpec.run]
  simp only [WordWrite.byte_step, Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  by_cases ok : 1 ≤ w.toNat ∧ w.toNat ≤ 8
  · have room : w.toNat ≤ buf.length := by omega
    have len : (uintLoop 8 w.toNat v).2.length = w.toNat := by
      rw [(uintLoop_eq _ _).2,VM.bigEndian_length]
    have good : ¬ (w.toNat = 0 ∨ w.toNat > 8) := by omega
    rw [if_neg good]
    have revLen : (uintLoop 8 w.toNat v).2.reverse.length = w.toNat := by simpa using len
    cases little <;> by_cases rest : (uintLoop 8 w.toNat v).1 = 0 <;>
      simp [guard,ok,rest,fill_eq _ _ _ room,fillLeft_eq _ _ _ room,
        List.take_left' len,List.take_left' revLen,failure,len]
  · have bad : w.toNat = 0 ∨ w.toNat > 8 := by omega
    simp [guard,ok,bad,failure]

/-- Callers need only the bytes forwarded to rs_write_value. -/
def serialize (little : Bool) (v : UInt64) (w : UInt8) : Option Bytes :=
  ((Dispatch.lookup "write_uint").bind (checked little v w (List.replicate 8 0))).join

theorem serialize_eq (little : Bool) (v : UInt64) (w : UInt8) :
    serialize little v w = WordWrite.writer.run little v w := by
  rw [serialize,← programs.1,write_uint little v w _ (by simp)]
  rfl

def pathBytes (width : Nat) (v : UInt64) : Option Bytes := do
  let buf ← (Dispatch.lookup "put_be").bind (address width v (List.replicate 8 0))
  return buf.take width

theorem pathBytes_eq (width : Nat) (v : UInt64) (size : width ≤ 8) :
    pathBytes width v = some (VM.bigEndian v.toNat width) := by
  rw [pathBytes,← programs.2,put_be width v _ (by simpa)]
  simp only [bind,Option.bind_some,List.take_left' (VM.bigEndian_length _ _)]
  rfl

end RegScript.CSource.WordStore
