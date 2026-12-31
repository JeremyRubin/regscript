import ExecPolicyPackCompactBytes
import RegScript.ReleaseWords

/-! The two arithmetic operands and the four packed-product operands
  share this numeric conversion with rs_extension_word. The branch
  sites, stack offsets and destination register differ. -/
namespace RegScript.RV64.SailProof.PolicyOp.Number

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Site where
  entry : Nat
  wide : Nat
  single : Nat
  done : Nat
  fail : Nat
  slot : Nat
  span : Nat
  reg : Nat

def tagged (w : Registers) (sel : Nat) :=
  let sign := rv.signed 8 sel
  put (put (put w 11 sign) 10 (rv.mask sign 255)) 12 15

def masked (w : Registers) := put (put w 10 (rv.mask (w 10) 240)) 11 32

/-- The optimizer assembles the low and high halves separately.
  Arguments are in descending order of significance. -/
def gather (op : Alu) (w : Registers) (p a b c d e f g h : Nat) :=
  let t := put (put (put (put (put w 10 p) 11 g) 12 f) 13 e) 14 h
  let t := put (put (put t 11 (op.left g 8)) 12 (op.left f 16)) 13 (op.left e 24)
  let t := put (put t 11 (op.join (t 11) h)) 12 (op.join (t 12) (t 13))
  let t := put (put (put (put t 13 d) 14 c) 15 b) 10 a
  let t := put (put t 13 (op.left d 32)) 14 (op.left c 40)
  let t := put (put t 13 (op.join (t 13) (t 14))) 11 (op.join (t 11) (t 12))
  let t := put t 15 (op.left b 48)
  let t := put t 13 (op.join (t 13) (t 15))
  put (put t 11 (op.join (t 11) (t 13))) 10 (op.left a 56)

structure ReadCode (code : List Insn) (site : Site) : Prop where
  tag : ∀ w, runSegment code rv 4 site.entry w =
    .read 1 (rv.plus (w 2) site.slot) fun sel =>
      let t := tagged w sel
      if t 10 < 15 then .tail (address site.wide) t else .tail (address (site.entry+4)) t
  bank : ∀ w, runSegment code rv 2 (site.entry+4) w =
    let t := put w 12 64
    if rv.signedKey (w 11) ≥ rv.signedKey 64 then .tail (address site.wide) t
    else .tail (address (site.entry+6)) t
  literal : ∀ w, runSegment code rv 3 (site.entry+6) w =
    let t := masked w
    if t 10 ≠ 32 then .tail (address site.single) t else .tail (address (site.entry+9)) t
  zero : ∀ w, runSegment code rv 2 (site.entry+9) w =
    .tail (address site.done) (put w site.reg 0)
  width : ∀ w, runSegment code rv 3 site.wide w =
    .read 8 (rv.plus (w 2) (site.span+8)) fun len =>
      let t := put (put w 10 len) 11 8
      if len ≠ 8 then .tail (address site.fail) t else .tail (address (site.wide+3)) t
  word : ∀ op w, runSegment code op 24 (site.wide+3) w =
    Pack.octets .number op (w 2) site.span fun p a b c d e f g h =>
      let t := gather op w p a b c d e f g h
      .tail (address site.done) (put t site.reg (op.join (t 11) (t 10)))
  length : ∀ w, runSegment code rv 3 site.single w =
    .read 8 (rv.plus (w 2) (site.span+8)) fun len =>
      let t := put (put w 10 len) 11 1
      if len ≠ 1 then .tail (address site.fail) t else .tail (address (site.single+3)) t
  byte : ∀ op w, runSegment code op 2 (site.single+3) w =
    .read 8 (op.plus (w 2) site.span) fun p =>
    .read 1 (op.plus p 0) fun b =>
      .tail (address site.done) (put (put w 10 p) site.reg b)

def operand (policy : Nat) (side : Bool) : Site :=
  ⟨policy + if side then 607 else 78, policy + if side then 846 else 508,
   policy + if side then 938 else 591, policy + if side then 943 else 596,
   policy+896, 576, 16, if side then 10 else 20⟩

abbrev Code (code : List Insn) (policy : Nat) (side : Bool) :=
  ReadCode code (operand policy side)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Number
