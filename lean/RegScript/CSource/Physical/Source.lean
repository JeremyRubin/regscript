import RegScript.CSource.Physical.Effects

namespace RegScript.CSource.Physical
open VM ReleaseWords EffectSimulation DeclaredBanks

def source (ord : Option Nat) (sel : UInt8) : Action ctx (ReleaseMachine.source ord sel) := by
  rw [←MemoryServices.source_eq]
  unfold MemoryServices.source
  cases tag : MemoryServices.decode sel ord.isSome with
  | reg r =>
    refine ⟨fun m => (m.cells.read r).map (fun v => (v,m)),fun m => ?_⟩
    change ((m.cells.read r).map (fun v => (v,m))).map _ = _
    rw [ResidentRegisters.File.read_eq]
    rfl
  | bytes bs => exact pureAction bs
  | ordinal => exact bindAction (liftAction ord) (fun v => pureAction [v.toUInt8])
  | invalid => exact failAction
  | bank id mode =>
    dsimp only [RestrictedC.BankSelector.lookup]
    split
    · exact readBank id mode
    · apply bindAction (liftAction ord)
      intro i
      -- Only the count is read; the physical step needs no list of live values.
      refine ⟨do let n ← (count id).run
                 guard (i < n)
                 (readBank id (if mode = MemoryServices.bankSelector.newest then i else n-1-i)).run, ?_⟩
      have related := bindStep (view (ctx := ctx)) (count id).correct fun n =>
        bindStep view (require view (i < n)) fun _ =>
          (readBank id (if mode = MemoryServices.bankSelector.newest then i else n-1-i)).correct
      simpa only [ReleaseMachine.bankCount,bind_assoc,pure_bind,MemoryServices.read_eq] using related

def words (ord : Option Nat) : ReleaseWords.Effects (Machine ctx) where
  codeByte := codeByte.run
  takeStream n := (takeStream n).run
  compactStream := compactStream.run
  source sel := (source ord sel).run
  debit n := (debit n).run
  write d v := (write d v).run

theorem words_sim (ord : Option Nat) :
    EffectSimulation.Words (view (ctx := ctx)) (words ord) (ReleaseMachine.effects ord) :=
  ⟨codeByte.correct,fun n => (takeStream n).correct,compactStream.correct,
    fun sel => (source ord sel).correct,fun n => (debit n).correct,fun d v => (write d v).correct⟩

end RegScript.CSource.Physical
