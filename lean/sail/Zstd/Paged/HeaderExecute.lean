import Zstd.Paged.HeaderReturn
import Zstd.Paged.Header
import Zstd.Paged.ABISetup

/-! Compose literal setup, table selection and the command loop at
    compressed_block for the planner and the visitor. -/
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


def Starts :=
  ∀ {domain : Nat → Prop} {u : Registers} {m : RAM} {work pc fuel : Nat} {s : Cpu}
    {prior : Option Zstd.Huffman},
    Compressed domain u m work → Link.AtPC text domain s fuel ZstdPC.block u m → u 1 = address pc →
    Coded.Previous domain u m work prior →
    Link.ThroughFills text domain (Outcome domain u m work pc prior) s

theorem Site.run (site : Site domain mode v w u initial seed m o start input c out count x)
    (startCode : Starts) (tables : Table.Executes Tables.parse)
    (hit : Link.AtPC text domain s fuel ZstdPC.block u m) :
    ThroughPages domain o.visit o.arg (Back domain v w u initial seed m o start input c out x) s := by
  have prev := site.current.entropy
  have header := startCode site.block hit site.call.link (prev.previous u site.call.state)
  apply ThroughPages.memory header.memory
  rintro _ (⟨bad,fail⟩ | ⟨_,_,_,_,_,_,_,h,path⟩)
  · exact .done (site.reject bad fail)
  have old := h.tables site.block (prev.tables u site.call.state)
  have table := Tables.header path (h.context site.block) (h.rom site.block prev.rom site.below)
    site.below h.sequence h.start h.stop old tables
  apply ThroughPages.memory table.memory
  intro _ steps
  exact (resume site.block site.loop h site.tape site.history prev.valid
    site.current.history site.current.size (site.call.block site.coded).2.2.2 steps).map
    (fun _ _ => site.reply h)

open Decode
open WordEncoding (Byte)

variable {body : List Byte} {pkt : Zstd.Prefix}

theorem execute (startCode : Starts) (tables : Table.Executes Tables.parse) :
    Executes domain mode v m body := by
  intro w initial pkt ctx _ src _ nz packet store space s k u z c out count frame active
  intro data len code bound ok coded nest hit
  obtain ⟨block,area,below⟩ := store.setup ctx src nz packet space active ok coded nest hit
  have bytes : dataPtr v pkt + (pack pkt.payload).size = v 11+v 12 := by
    rw [dataPtr,pack.size,src.len,packet.length]; omega
  have sep := store.input
  have off : v 11 ≤ dataPtr v pkt := by unfold dataPtr; omega
  have site : Site domain mode v w u initial (seedBytes v m) z (output mode v w pkt)
      (dataPtr v pkt) (pack pkt.payload) c out count code := by
    refine ⟨ctx,space,frame,active,rfl,ok.1,coded,nest,block,area,below,store.above,
      by omega,?_,?_⟩
    · have stop : (output mode v w pkt).start + (output mode v w pkt).tape.size =
          dataPtr v pkt := by simp [output,ByteArray.size,dataPtr]
      have first : (output mode v w pkt).start = v 11+5 := rfl
      omega
    intro on
    have plan : mode = .plan := by
      apply Classical.byContradiction
      intro h
      simp [output,h] at on
    have split := src.apart nz plan
    rw [← src.len] at split
    simp only [output,if_pos plan,Output.lastBytes]
    unfold pages at split
    omega
  exact site.run startCode tables hit
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
