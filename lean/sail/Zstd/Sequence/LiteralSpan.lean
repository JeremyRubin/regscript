import Zstd.Sequence.CopyDispatchState
import Zstd.Sequence.CopyRaw

/-! The backing span of a literal run has the requested length for
    a raw block and one byte for a repeated block. A call to memcpy
    additionally requires disjoint source and destination spans. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

structure LiteralSpan (domain : Nat → Prop) (w : Registers) (a : RAM)
    (base pos n src tag : Nat) : Prop extends CopyDispatchInput domain w a base pos n where
  frame : Mapped domain 112 (w 2)
  stackEnd : w 2+112 ≤ 2^64
  data : w 2+112 ≤ src
  target : w 2+112 ≤ base+pos
  plain : tag ≤ 1
  kind : readLE a 4 (w 2+104) = tag
  source : readLE a 8 (w 2+96) = src
  bound : src+(if tag = 0 then n else 1) < 2^64
  bytes : Mapped domain (if tag = 0 then n else 1) src
  room : base+pos+n ≤ 2^64
  dest : Mapped domain n (base+pos)
  apart : tag = 0 → base+pos+n ≤ src ∨ src+n ≤ base+pos
  enough : n ≤ w 24
  lowCount : w 24 < 2^31

def literalData (w : Registers) (a : RAM) (dst src n tag : Nat) :=
  let m := copyDispatchRAM a (w 2) n dst
  if tag = 0 then copyRawRAM w m dst src n else Link.fillBytes m dst (a src).toNat n

def literalRAM (w : Registers) (a : RAM) (dst src n tag : Nat) :=
  if n = 0 then copyCountRAM a (w 2) 0
  else storeLE (literalData w a dst src n tag) 4 (w 2+108) (w 24-n)

def LiteralKept (w r : Registers) : Prop :=
  ∀ i, i ≠ 1 → i ≠ 19 → volatile i = false → r i = w i

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
