import ExecExtensionInvoke

namespace RegScript.RV64.SailProof.ExtensionOp.Callback

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}


def query (start : Nat) : Site := ⟨start+95,start+530,192,1240⟩

def path (start : Nat) : Site := ⟨start+366,start+530,192,1240⟩

variable {writer : Nat}

theorem txgetCall (code : TxGet.Code (loadLinked text 0) start word writer)
    (fieldArg : rv.plus (w 20) 0 = field) :
    callSegment (loadLinked text 0) (query start) w field ∧
    responseSegment (loadLinked text 0) (query start) := by
  subst field
  exact ⟨code.invoke rv w,code.present rv⟩

private theorem swap (w : Registers) (user index start : Nat) :
    LoadPath.request rv w user index start =
      argument w user index 256 (rv.plus (w 2) 1240) (start+371) := by
  funext i
  unfold argument LoadPath.request put
  by_cases a : i = 11
  · subst i; rfl
  simp only [if_neg a]

theorem pathCall (code : LoadPath.Code (loadLinked text 0) start byte word) (w : Registers) :
    callSegment (loadLinked text 0) (path start) w 256 ∧
    responseSegment (loadLinked text 0) (path start) := by
  refine ⟨?_,code.present rv⟩
  have step := code.invoke rv w
  simp only [swap] at step
  exact step

theorem restore {site : Site} {a : RAM} {ok : Option Bytes}
    (done : Resume domain text s site w a data ok)
    (none : ok = Option.none → ∀ t, Restores w t → t 10 = 0 →
      Link.AtPC text domain s 3 site.fail t a → Link.ThroughMemory text domain post s)
    (some : ∀ bs, ok = Option.some bs → ∀ t, Restores w t → t 10 = 0 →
      Link.AtPC text domain s 3 (site.pc+8) t a → Returned domain a (w 2+site.output) data bs →
      Link.ThroughMemory text domain post s) :
    Link.ThroughMemory text domain post s := by
  obtain ⟨t,held,zero,hit,value⟩ := done
  cases ok with
  | none => exact none rfl t held zero hit
  | some bs => exact some bs rfl t held zero hit (value bs rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Callback
