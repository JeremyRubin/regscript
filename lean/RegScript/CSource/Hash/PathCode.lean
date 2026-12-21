import RegScript.CSource.Hash.Path
import RegScript.CSource.Hash.Parser
import RegScript.CSource.Dispatch.Switch

namespace RegScript.CSource.PathCode
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem program : Clang.read Hash.importedPath = Dispatch.lookup "path" :=
  Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 7) (by decide))

def read (p : Program) := HashPath.decode (p.tree false)

theorem imported : (Clang.read Hash.importedPath).bind read = some HashPath.program := by
  cases ok : Clang.read Hash.importedPath with
  | none => rw [program] at ok; contradiction
  | some p =>
    rw [Option.bind_some,read,← Clang.sound ok]
    exact (Option.some_get HashPath.decoded).symm

def code : PathSpec := (((Dispatch.lookup "path").bind read).get (by
  rw [← program,imported]; rfl)).2

theorem code_eq : code = HashPath.rules := by
  unfold code
  simp only [← program,imported,Option.get_some,HashPath.rules]

end RegScript.CSource.PathCode
