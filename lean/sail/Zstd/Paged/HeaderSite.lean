import Zstd.Paged.HeaderPost
import Zstd.Paged.HeaderResume
import Zstd.Paged.HeaderValid

/-! Caller facts needed while running one compressed block. Unlike the
    current chunk, the *whole* encoded input must remain available to
    the next block, even after planner updates and page delivery. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}


variable {o : Output} {seed b e : RAM} {tail : ByteArray} {p : Pending} {out : Zstd.Bytes}
  {recent : Zstd.Recent} {seq : Zstd.SeqState} {stream : Zstd.SeqStream}

variable {mode : Mode} {w : Registers} {start x count : Nat} {input : ByteArray}
  {initial : RAM} {c : Zstd.Cursor} {ds : List Delivery}


structure Site (domain : Nat → Prop) (mode : Mode) (v w u : Registers)
    (initial seed m : RAM) (o : Output) (start : Nat) (input : ByteArray)
    (c : Zstd.Cursor) (out : Zstd.Bytes) (count x : Nat) : Prop where
  outer : Decode.Context domain mode v w
  space : Decode.Space domain v w o start input
  frame : Decode.Frame v w initial m
  current : Decode.Active o start input (Entropy domain (Decode.base w+96) (v 10)) seed m c out
  header : x = readLE m 3 (start+c.offset)
  valid : Decode.Valid x (input.size-c.offset) count
  coded : Decode.kind x = 2
  call : Decode.Nested w u (start+c.offset) (input.size-c.offset) count x
    (Decode.limit o.size out.size)
  block : Compressed domain u m (v 10)
  area : Area domain o (Block.sp u) (u 10) (v 10) (u 11) (u 11+u 12)
  below : dataAddress+rodata.length ≤ Block.sp u-320
  above : v 2 ≤ v 10
  source : start + input.size ≤ v 10 ∨ v 10+9216 ≤ start
  tape : o.start+o.tape.size ≤ v 10 ∨ v 10+9216 ≤ o.start
  last : o.last ≠ 0 → start + input.size ≤ o.last ∨ o.last+o.lastBytes ≤ start

def Back (domain : Nat → Prop) (v w u : Registers)
    (initial seed m : RAM) (o : Output) (start : Nat) (input : ByteArray)
    (c : Zstd.Cursor) (out : Zstd.Bytes) (x : Nat) :=
  Decode.NestedReturn domain v w u initial x (Decode.WireEffect o start input
    (Entropy domain (Decode.base w+96) (v 10)) seed m c out)

variable (site : Site domain mode v w u initial seed m o start input c out count x)
include site

theorem Site.loop : Loop.Space domain u (v 10) o m (Decode.resumePC x) :=
  ⟨Tables.region site.block site.current.entropy.rom site.below,site.area,
    (site.call.block site.coded).2.2.1.trans site.space.ptr.symm,site.call.link⟩

theorem Site.history : Loop.Entropy domain u (v 10) m c.state := by
  refine ⟨site.current.entropy.tables _ site.call.state,?_,site.current.entropy.positive⟩
  rw [site.call.state]
  exact site.current.entropy.recent

theorem Site.reject (bad : wire u m c.tree = none)
    (fail : Coded.Rejected domain u m (v 10) (Decode.resumePC x) s) :
    Back domain v w u initial seed m o start input c out x s [] := by
  obtain ⟨k,r,z,same,no,leave,path⟩ := fail
  have intact : Untouched u (v 10) o m z := by
    have := site.block.frame
    exact fun i l work _ _ _ => leave i (by omega) (by omega) (by omega)
  rw [chunk site.current site.valid site.coded site.call] at bad
  have failed := site.current.badLiterals site.header site.valid site.coded bad
  refine ⟨k,r,z,0,same,intact.frame site.outer site.space site.above site.call.state site.frame,
    (fun nz => (nz no).elim),?_,path⟩
  rw [Decode.WireEffect,failed]
  exact no
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
