import Zstd.Paged.HeaderSite

/-! Transport the linked loop result to the wire decoder. A successful
    loop supplies every pending symbol, including any trailing literals,
    so its actual trace and successor state can be used verbatim. -/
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


theorem Site.reply (site : Site domain mode v w u initial seed m o start input c out count x)
    (h : Success domain u m (v 10) c.tree t a base tail p tree)
    (result : Finished domain u (v 10) o (Decode.resumePC x) seed a out tail p c.state s ds) :
    Back domain v w u initial seed m o start input c out x s ds := by
  obtain ⟨z,keep,k,r,e,saved,path,outside,status⟩ := result
  have same := fromHeader site.block h.outside keep
  have free := same.unchanged site.block outside
  have frame := free.frame site.outer site.space site.above site.call.state site.frame
  have agree := h.agree
  rw [chunk site.current site.valid site.coded site.call] at agree
  have valid := site.current.entropy.valid
  have model := site.current.compressed site.header site.valid site.coded valid h.stored.valid agree
  cases run : cursorBlock o tail p out c.state with
  | none =>
    rw [run] at status model
    refine ⟨k,r,e,0,saved,frame,(fun nz => (nz status).elim),?_,path⟩
    rw [Decode.WireEffect,model]
    exact status
  | some triple =>
    obtain ⟨made,state,steps⟩ := triple
    rw [run] at status model
    obtain ⟨one,bound,hist,next,delivery,marked⟩ := status
    obtain ⟨lit,complete⟩ := cursorBlock_drains valid run
    have size := h.stored.valid.size complete
    have rows := h.after site.block site.area keep outside site.call.state site.below
      site.current.entropy.rom (blockValid valid run) next
    have all : o.ptr+184 ≤ v 2 := by rw [site.space.ptr]; exact site.outer.bounds.2.1
    have data := free.input site.space site.area.record all site.source site.last site.current.bytes
    have active : Decode.Active o start input (Entropy domain (Decode.base w+96) (v 10))
        seed e ⟨c.offset+3+Decode.payload x,tree,state⟩ made :=
      ⟨site.valid.endPtr,bound,hist,data,rows⟩
    refine ⟨k,r,e,made.size,saved,frame,fun _ => active.position site.space,?_,path⟩
    simp only [Option.bind_some,complete,Option.map_some] at model
    rw [Decode.WireEffect,model]
    refine ⟨one,rfl,active,delivery,?_⟩
    simp only [Zstd.Decoded.trace,ByteArray.size_data,size]
    exact same.marked site.block site.area marked
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
