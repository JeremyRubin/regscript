import Zstd.Paged.LiteralPlainState
import Zstd.Huffman.Queue

/-! The remaining literals of one block. A Huffman stream may still
    fail even when its number of requested symbols is known. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

inductive Pending where
  | plain (tag src : Nat) (data : ByteArray)
  | coded (tree : Zstd.Huffman) (width : Nat) (ss : List Segment)

def Pending.count : Pending → Nat
  | .plain _ _ data => data.size
  | .coded _ _ ss => remaining ss

def Pending.drain : Pending → Option ByteArray
  | .plain _ _ data => some data
  | .coded _ _ ss => Zstd.LiteralSource.drain .empty ss

def Pending.take (p : Pending) (n : Nat) : Option (ByteArray × Pending) :=
  match p with
  | .plain tag src data =>
    some (data.extract 0 n,.plain tag (src + Literal.sourceStep tag n)
      (data.extract n data.size))
  | .coded tree width ss => (copy .empty n ss).map fun (b,q) => (b,.coded tree width q)

structure Pending.Plain (sp lo hi tag src : Nat) (m : RAM) (data : ByteArray) : Prop where
  start : lo ≤ src
  stop : src + Literal.span tag data.size ≤ hi
  plain : tag ≤ 1
  small : data.size < 2^31
  pointer : readLE m 8 (sp+96) = src
  kind : readLE m 4 (sp+104) = tag
  count : readLE m 4 (sp+108) = data.size
  bytes : ∀ i (h : i < data.size), m (src + Literal.sourceStep tag i) = data[i]

def Pending.Stored (domain : Nat → Prop) (sp frame work lo hi : Nat)
    (m : RAM) : Pending → Prop
  | .plain tag src data => Pending.Plain sp lo hi tag src m data
  | .coded tree width ss => ∃ idx, Emit.Queue domain m (sp+96) frame work lo hi tree idx width ss

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
