import ExecPolicyTimelockAmountFinish

/-! The single-byte path and the loop converge at the last digit.
  Its mask is always 127 because the index now equals length minus one. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open ScriptDecode
variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {policy pc fuel p table i acc n : Nat} {kind b top : UInt8} {xs : Bytes} {neg : Bool}


private theorem lastBits (w : Registers) (b : Nat) :
    let u := lastDigit rv w b
    u 12 = rv.join (rv.left (rv.mask 127 b) (rv.left (w 15) 3 % 64)) (w 14) ∧
      u 13 = rv.ltU (rv.signedKey (srai (rv.left (w 10) 56) 56)) (rv.signedKey 0) :=
  ⟨rfl, rfl⟩

private theorem lastKept (op : Alu) (w : Registers) (b : Nat) :
    Preserved w (lastDigit op w b) := by
  unfold lastDigit
  iterate 9 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

theorem AmountCode.lastByte (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+644) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (op : w 18 = kind.toNat)
    (addr : w 12 = p) (len : w 13 = i+1) (high : w 10 = top.toNat)
    (value : w 14 = acc) (offset : w 15 = i)
    (span : SourceOp.Borrow domain m (p + i) [top]) (bound : i ≤ 4) (small : acc < 256 ^ i) :
    AmountResult text domain s v pc policy table kind m
      (signedAmount (decide (128 ≤ top.toNat)) (acc + 256 ^ i * magnitude [] top)) := by
  have count : rv.plus (w 15) 1 = w 13 := by
    rw [offset, len]
    exact Nat.mod_eq_of_lt (by omega)
  have branch := code.last rv w
  rw [if_pos (show put w 16 (rv.plus (w 15) 1) 16 = w 13 from count)] at branch
  let t := put w 16 (rv.plus (w 15) 1)
  have next : Link.AtPC text domain s (fuel+2) (policy+648) t m :=
    hit.then_tail image (by decide) branch
  have room : p + i+1 < 2^64 := span.room
  have step : Link.AtPC text domain s (fuel+2+10) (policy+658) (lastDigit rv t top.toNat) m := by
    apply next.then_segment image (by decide)
    rw [code.sign, show t 12 = p from addr, show t 15 = i from offset,
      show rv.plus p i = p + i from Nat.mod_eq_of_lt (by omega),
      show rv.plus (p + i) 0 = p + i from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load span.mapped (span.bytes 0 top rfl) (Link.Reaches.tail _ _ _ _)
  obtain ⟨word, bit⟩ := lastBits t top.toNat
  have shift : rv.left (t 15) 3 = 8 * i := by
    rw [show t 15 = i from offset]
    change (i <<< 3)%2^64 = _
    rw [Nat.shiftLeft_eq]
    omega
  obtain ⟨assembled, fits⟩ := digit.append (top%128) small (by omega)
  rw [(digit.mask top).1, shift, show t 14 = acc from value, assembled] at word
  rw [show t 10 = top.toNat from high, amountSignByte] at bit
  have cap : 256^(i+1) ≤ 256^5 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have kept : Preserved w (lastDigit rv t top.toNat) :=
    Preserved.trans (.put_reg _ 16 _ rfl) (lastKept _ _ _)
  rw [magnitude]
  exact code.finish layout image step (frame.keep kept (fun _ _ _ => rfl)) ptr op word
    (by omega) bit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
