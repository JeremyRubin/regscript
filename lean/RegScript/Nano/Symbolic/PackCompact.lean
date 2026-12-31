import RegScript.Nano.Symbolic.Load

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def chargedWrite (dst : Nat) (v : Value) : Handler :=
  charge (VM.units v.length) (lastStep (write dst v))

theorem chargedWrite_eq (dst : Nat) (v : Value) (bs : Bytes) (ok : readValue env v = bs) :
    Correct env ctx (chargedWrite dst v) (do
      ReleaseMachine.debit (VM.units bs.length)
      ReleaseMachine.write dst bs) := by
  subst bs
  rw [show (readValue env v).length = v.length from List.length_map _]
  exact charge_eq _ (writeLast_eq dst v)

def tagged (tag : UInt8) (width : Nat) (x : BVExpr 64) : Value :=
  literal tag :: (encode width x).reverse

theorem tagged_eq (tag : UInt8) (width : Nat) (x : BVExpr 64) :
    readValue env (tagged tag width x) =
      tag :: (VM.bigEndian (value64 env x).toNat width).reverse := by
  simp only [tagged, readValue, List.map_cons, List.map_reverse, encode_eq]
  rfl

def packCompact (os : List Nat) (dst : Nat) : Handler :=
  operand os fun v => ensure (v.length = 8) <|
    let x := wordNumber v
    choose (below x 253) (chargedWrite dst [.extract 0 8 x]) <|
    choose (below x (2^16)) (chargedWrite dst (tagged 253 2 x)) <|
    choose (below x (2^32)) (chargedWrite dst (tagged 254 4 x))
      (chargedWrite dst (tagged 255 8 x))

theorem packCompact_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (packCompact os dst)
      (ReleaseWords.boundary (ReleaseMachine.effects os.head?) 0x2c dst) := by
  simp only [packCompact, ReleaseWords.boundary]
  refine operand_eq os fun v => ?_
  rw [show (readValue env v).length = v.length from List.length_map _, ← wordNumber_eq]
  refine ensure_eq _ fun _ => ?_
  generalize wordNumber v = x
  simp only [ReleaseWords.compact, ReleaseMachine.effects, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, show (65535 : UInt64).toNat = 65535 from rfl,
    show (4294967295 : UInt64).toNat = 4294967295 from rfl]
  apply choose_eq _ (below_eq x 253 (by decide))
  · intro small
    rw [if_pos (show (value64 env x).toNat < (253 : UInt64).toNat from small)]
    apply chargedWrite_eq
    rfl
  · intro large
    rw [if_neg (show ¬ (value64 env x).toNat < (253 : UInt64).toNat from large)]
    apply choose_eq _ (below_eq x (2^16) (by decide))
    · intro h
      rw [if_pos (show (value64 env x).toNat ≤ 65535 by omega)]
      exact chargedWrite_eq _ _ _ (tagged_eq _ _ _)
    · intro h
      rw [if_neg (show ¬ (value64 env x).toNat ≤ 65535 by omega)]
      apply choose_eq _ (below_eq x (2^32) (by decide))
      · intro h'
        rw [if_pos (show (value64 env x).toNat ≤ 4294967295 by omega)]
        exact chargedWrite_eq _ _ _ (tagged_eq _ _ _)
      · intro h'
        rw [if_neg (show ¬ (value64 env x).toNat ≤ 4294967295 by omega)]
        exact chargedWrite_eq _ _ _ (tagged_eq _ _ _)

end RegScript.NanoBase.Symbolic.Frame
