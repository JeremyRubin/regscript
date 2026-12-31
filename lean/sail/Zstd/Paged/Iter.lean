import Zstd.Paged.IterResolve
import RegScript.Zstd.Sequence.First

/-! A wire step can reject a zero distance after resolving the
    history. The linked output selector sees the zero first, so the
    corresponding witness still includes the decoded lengths. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Iter

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

def Prepared (domain : Nat → Prop) (u : Registers) (work : Nat) (z : RAM)
    (stream : Zstd.SeqStream) (n room : Nat) (cmd : Zstd.Command) (s : Cpu) :=
  cmd.step.distance = cmd.recent.first ∧ cmd.step.literals ≤ n ∧
  3 ≤ cmd.step.length ∧ cmd.step.length ≤ room ∧
  ∃ k b a, Regs u b work room n (stream.count-1) cmd ∧
    Slots domain u work a (Tables.project (next stream cmd)) cmd.recent n ∧
    readLE a 8 (sp u+40) = cmd.left ∧ Kept u z a ∧
    Link.AtPC text domain s k (ZstdPC.block+1182) b a

def Result (domain : Nat → Prop) (u : Registers) (work : Nat) (z : RAM)
    (stream : Zstd.SeqStream) (n room : Nat) (decoded : Option Zstd.Command) (s : Cpu) :=
  (decoded = none ∧ IterationFailure domain u z s) ∨
    ∃ cmd, decoded = (if cmd.step.distance = 0 then none else some cmd) ∧
      Prepared domain u work z stream n room cmd s

variable {domain : Nat → Prop} {u b : Registers} {initial z : RAM} {s : Cpu}
  {work fuel room n : Nat} {stream : Zstd.SeqStream} {recent : Zstd.Recent}

theorem Result.success {cmd : Zstd.Command}
    (res : Result domain u work z stream n room (some cmd) s) :
    0 < cmd.recent.first ∧ Prepared domain u work z stream n room cmd s := by
  rcases res with ⟨bad,_⟩ | ⟨c,decoded,ready⟩
  · contradiction
  split at decoded
  · contradiction
  obtain rfl := Option.some.inj decoded
  exact ⟨by have := ready.1; omega,ready⟩

open Zstd.Sequence.FirstRequest in
private theorem describe (stream : Zstd.SeqStream) (recent : Zstd.Recent)
    (l o d : Zstd.Entry) (x y mb lb : Nat) :
    view (command stream l o d x y mb lb recent) =
      iterCommand (Tables.project stream) (distances recent) l o d x y mb lb := by
  simp only [view,command,nextStates,iterCommand,nextLL,nextOff,nextML,Tables.project,nextLeft,
    commandLeft,afterFields]
  by_cases last : stream.count = 1 <;> simp only [last,↓reduceIte] <;> rfl

open Classical Zstd.Sequence.FirstRequest in
theorem step (hit : Link.AtPC text domain s fuel (ZstdPC.block+958) b z)
    (region : Region domain u initial work)
    (valid : stream.tables.Valid) (indices : stream.states.InRange stream.tables)
    (bounds : (Tables.project stream).Bounds) (size : stream.input.size ≤ 131072)
    (live : 0 < stream.count) (count : stream.count ≤ 131072)
    (fit : n+room ≤ 131072) (positive : 0 < recent.first)
    (regs : LoopRegs u b work room (Tables.project stream))
    (mem : Slots domain u work z (Tables.project stream) recent n) :
    Result domain u work z stream n room
      (Zstd.seqStep Zstd.seqOps Zstd.bitRead stream.input stream.tables stream.states stream.left
        n room recent (stream.count-1)) s := by
  obtain ⟨l,o,d,x,y,mb,lb,r⟩ := Zstd.Sequence.request (s := stream) valid indices
  have ll := stream.tables.ll.entryBound l (Array.mem_of_getElem? r.ll)
  have off := stream.tables.of.entryBound o (Array.mem_of_getElem? r.off)
  have ml := stream.tables.ml.entryBound d (Array.mem_of_getElem? r.ml)
  have path := Block.iterate hit region regs mem.state mem.rom mem.remaining bounds size live
    count fit r.ll r.off r.ml r.lit r.mat r.mlBits r.llBits r.mlBase r.llBase ll off ml
  by_cases bad : Bad stream o x y mb lb n room
  · rw [if_pos (.inl bad)] at path
    exact .inl ⟨r.reject bad,path⟩
  rw [r.outcome live bad recent]
  by_cases short : Truncated stream l o d x y
  · rw [if_pos short]
    rw [if_pos (.inr short)] at path
    exact .inl ⟨rfl,path⟩
  rw [if_neg short]
  change ¬(Tables.project stream).badRequest o.symbol x y mb lb n room at bad
  change ¬(Tables.project stream).truncated l o d x y at short
  rw [if_neg (not_or.mpr ⟨bad,short⟩)] at path
  obtain ⟨_,_,_,extra,keep,bits,go⟩ := path
  unfold SequenceStart.badRequest at bad
  have minimum : 3 ≤ matchSize (Tables.project stream) o.symbol x mb :=
    Nat.le_trans r.minimum (Nat.le_add_right _ _)
  refine .inr ⟨command stream l o d x y mb lb recent,rfl,rfl,?_,minimum,?_,?_⟩
  · change literalSize (Tables.project stream) o.symbol x y lb ≤ n
    omega
  · change matchSize (Tables.project stream) o.symbol x mb ≤ room
    omega
  exact mem.resolve region bounds size positive r.ll r.off r.ml ll off ml
    (by omega) (by omega) extra keep bits go (describe _ _ _ _ _ _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Iter
