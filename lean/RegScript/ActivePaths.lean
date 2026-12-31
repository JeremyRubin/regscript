import RegScript.ReleaseSpend

namespace RegScript.ReleaseHost

/-- Given an authenticated envelope and the physical witness used to
authenticate it, recover the selected leaf and leaf-to-root siblings. -/
def selectedPath (e : ReleaseHost.Envelope) (witness : List Bytes) :
    Option Extensions.TxGet.AuthenticatedPath := do
  let 0xdb :: path ← witness[2]? | none
  let siblings := (List.range (path.length / 32)).map fun i => (path.drop (32*i)).take 32
  if h : e.leaf.length = 32 ∧ path.length = 32 * siblings.length ∧
      (∀ x ∈ siblings, x.length = 32) ∧ siblings.length ≤ 128 then
    return ⟨⟨e.leaf.toArray, by simpa using h.1⟩,siblings,h.2.2.1,h.2.2.2⟩
  else none

end RegScript.ReleaseHost
