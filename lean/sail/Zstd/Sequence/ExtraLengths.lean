import Zstd.Sequence.Bases
import Zstd.Sequence.ExtraFields
import Zstd.Sequence.ExtraRun
import Zstd.Sequence.ExtraVerifier

/-! Compare the two linked length guards with their wire base
    and extra fields. Both paths leave RAM unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u v w : Registers} {m a : RAM}
  {q : SequenceStart} {work room n fuel base x y : Nat} {l o d : Zstd.Entry}

theorem WidthsReady.literal (fields : WidthsReady u v w work a q l o d)
    (regs : LoopRegs u v work room q) (region : Region domain u m work)
    (slots : StateSlots u work a q.input q.tables q.ll q.off q.ml)
    (rom : Link.Rodata domain dataAddress rodata a) (bounds : q.Bounds)
    (pos : q.left < 2^31) (lit : l.symbol < 36)
    (ml : w 17 = x) (ll : w 6 = y) (enough : w 7 ≤ q.left)
    (size : n < 2^31) (count : readLE a 4 (sp u+108) = n)
    (ref : Zstd.Wire.llBase[l.symbol]? = some base)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1032) w a) :
    let t := literalRegs rv w n base
    t 13 = window q.input q.left 0 ∧ t 11 = window q.input q.left o.symbol ∧
      t 28 = window q.input q.left (o.symbol+x) ∧ t 24 = n ∧
      t 22 = literalSize q o.symbol x y base ∧
      Link.AtPC text domain s (fuel+16)
        (if n < literalSize q o.symbol x y base then ZstdPC.block+502 else ZstdPC.block+1048) t a := by
  intro t
  have stk := (fields.kept 2 (by decide)).trans regs.stack
  have := region.input.top
  have := region.input.fits 2
  have idx : w 13 < 36 := by rw [fields.length]; exact lit
  obtain ⟨mapped,arr,low⟩ := llBase_read rom idx
  rw [← fields.length] at ref
  have eq := Option.some.inj (arr.symm.trans ref)
  have path := zstd_sequence_extra.length verifier_image hit (by omega)
    (fun i lo hi => region.input.mapped i (by omega) (by omega))
    (show readLE a 4 (w 2+108) = n by rw [stk,count]) idx mapped eq
  have := fields.llWidth
  have := fields.total
  have := fields.used
  obtain ⟨word,afterOff,afterMl,num,len⟩ := literalRegs.fields
    (show extraStart rv w = window q.input q.left 0 from
      fields.aligned slots bounds regs.bits (by omega))
    fields.offset ml ll (by omega) (by omega) (by omega) (show base < 2^17 by omega) size
  dsimp only at path
  rw [num,len] at path
  exact ⟨word,afterOff,afterMl,num,len,path⟩

theorem matchLength {off symbol : Nat} (rom : Link.Rodata domain dataAddress rodata a)
    (mat : symbol < 53) (idx : w 16 = symbol) (ref : Zstd.Wire.mlBase[symbol]? = some base)
    (word : w 11 = window q.input q.left off) (ml : w 17 = x)
    (small : x ≤ 16) (occ : off+x ≤ 49) (enough : off+x ≤ q.left) (space : w 27 = room)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1048) w a) :
    let t := matchRegs rv w base
    t 21 = matchSize q off x base ∧ t 11 = 0 ∧
      Link.AtPC text domain s (fuel+11)
        (if room < matchSize q off x base then ZstdPC.block+503 else ZstdPC.block+1059) t a := by
  intro t
  have valid : w 16 < 53 := by rw [idx]; exact mat
  obtain ⟨mapped,arr,low⟩ := mlBase_read rom valid
  rw [← idx] at ref
  have eq := Option.some.inj (arr.symm.trans ref)
  have path := zstd_sequence_extra.matchSize verifier_image hit valid mapped eq
  obtain ⟨length,zero⟩ := matchRegs.fields word ml small occ enough (show base < 2^17 by omega)
  obtain ⟨_,_,keep⟩ := matchRegs.values rv w base
  dsimp only at path
  rw [keep 27 (by decide),space,length] at path
  exact ⟨length,zero,path⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
