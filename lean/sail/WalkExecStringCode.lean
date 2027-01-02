import WalkExecBudget
import WalkCharges

/-! Run the linked four-unit debit for an assigned string. The compiler
  sign-extends both 32-bit words for the test and stores their low
  words, including when the spent counter wraps. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {addr start writer site fuel pc owner : Nat}
  {work : Work} {calls : UInt32} {b id : UInt8}

def specialPtr (id : UInt8) := 0x1bdd7 + 32 * id.toNat

def stringTest (op : Alu) (t : Registers) (left : Nat) :=
  put (put t 11 (op.signed 32 left)) 14 (op.plus 0 4)

def stringArgs (op : Alu) (t : Registers) (spent : Nat) :=
  let r := put (put t 14 (op.signed 32 spent)) 11 (op.plus (t 11) (2^64-4))
  let r := put (put r 12 (op.left (t 12) 5)) 14 (op.plus (r 14) 4)
  let r := put (put r 11 0x1c000) 11 (op.plus 0x1c000 (2^64-553))
  let r := put (put r 12 (op.plus (r 11) (r 12))) 11 (op.plus (t 13) 0)
  put (put r 13 (op.plus 0 32)) 10 (op.plus (t 19) 0)

structure StringCode (code : List Insn) (start writer : Nat) : Prop where
  test : ∀ op t, runSegment code op 3 (start+440) t =
    .read 4 (op.plus (t 19) 20) fun left =>
      let r := stringTest op t left
      if r 11 < r 14 then .tail (address (start+65)) r else .tail (address (start+443)) r
  debit : ∀ op t, runSegment code op 12 (start+443) t =
    .read 4 (op.plus (t 19) 16) fun spent =>
      .write 4 (op.plus (t 19) 16) (op.low (op.plus (op.signed 32 spent) 4)) <|
      .write 4 (op.plus (t 19) 20) (op.low (op.plus (t 11) (2^64-4))) <|
        .tail (address (start+455)) (stringArgs op t spent)
  target : RV64.Replay.callTarget code (start+455) = some (address writer)
  fail : ∀ op w, runSegment code op 2 (start+65) w =
    .tail (address (start+154)) (put w 10 (op.plus 0 0))
  back : ∀ t, runSegment code rv 1 (start+457) t = .tail (address (start+154)) t

private theorem balanceCheck (left : UInt32) :
    rv.signed 32 left.toNat < rv.plus 0 4 ↔ left.toNat < 4 := by
  change sx 32 left.toNat < 4 ↔ _
  unfold sx
  split <;> omega

private theorem subtract (left : UInt32) (enough : 4 ≤ left.toNat) :
    rv.low (rv.plus (rv.signed 32 left.toNat) (2^64-4)) = (left-(4:Nat).toUInt32).toNat := by
  have := left.toNat_lt
  have cost : (4:Nat).toUInt32 ≤ left := UInt32.le_iff_toNat_le.mpr enough
  simp only [rv, add, sx, UInt32.toNat_sub_of_le _ _ cost]
  change _ = left.toNat-4
  split <;> omega

theorem StringCode.balance (code : StringCode (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+440) t m)
    (entry : DequeCaller domain v caller pc) (machine : t 19 = v 10)
    (budget : ExecBudget v m work calls) :
    Link.AtPC text domain s (fuel+3)
      (if work.remaining.toNat < 4 then start+65 else start+443)
      (stringTest rv t work.remaining.toNat) m := by
  have := entry.machine
  have := entry.room
  apply hit.then_segment image (by decide)
  rw [code.test, machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => entry.mapped i (by omega) (by omega)) budget.balance ?_
  dsimp only
  rw [show stringTest rv t work.remaining.toNat 11 = rv.signed 32 work.remaining.toNat from rfl,
    show stringTest rv t work.remaining.toNat 14 = rv.plus 0 4 from rfl]
  simp only [balanceCheck]
  split <;> exact Link.Reaches.tail _ _ _ _

def stringRegs (t : Registers) (work : Work) (start : Nat) :=
  let r := stringTest rv t work.remaining.toNat
  put (stringArgs rv r work.spent.toNat) 1 (address (start+457))

theorem StringCode.funded (code : StringCode (loadLinked text 0) start writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+443) (stringTest rv t work.remaining.toNat) m)
    (entry : DequeCaller domain v caller pc) (machine : t 19 = v 10)
    (budget : ExecBudget v m work calls) (enough : 4 ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+12+2) writer (stringRegs t work start)
      (receipt v m (bodyCost work 4)) := by
  let r := stringTest rv t work.remaining.toNat
  have := entry.machine
  have := entry.room
  have pay : Link.AtPC text domain s (fuel+12) (start+455)
      (stringArgs rv r work.spent.toNat) (receipt v m (bodyCost work 4)) := by
    apply hit.then_segment image (by decide)
    change Link.Reaches _ (runSegment _ _ _ _ r) _ _
    have addr : r 19 = v 10 := machine
    rw [code.debit,addr,
      show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => entry.mapped i (by omega) (by omega)) budget.spent ?_
    exact Link.Reaches.store (add_units work.spent (n := 4) (by decide))
      (Link.Reaches.store (subtract work.remaining enough) (Link.Reaches.tail _ _ _ _))
  exact pay.then_tail image (by decide) (RV64.Replay.direct_call code.target _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
