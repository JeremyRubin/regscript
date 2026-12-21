import RegScript.Nano.Operand.Write
import RegScript.Nano.Circuit.Product

namespace RegScript.NanoBase.SiteCache
open OperandFrame CandidateProbe

private def compare (old fresh : Layout 32 m) (clear : Body m) : List (Fin 32) → Body m
  | [] => .skip
  | i::is => let tail := compare old fresh clear is
    .branch (old.pin i) (.branch (fresh.pin i) tail clear) (.branch (fresh.pin i) clear tail)

private theorem compare_eq (old fresh : Layout 32 m) (clear : Body m) (is : List (Fin 32)) (f : Frame m) :
    run (compare old fresh clear is) f =
      if ∀ i∈is,old.get f i=fresh.get f i then some f else run clear f := by
  induction is with
  | nil => simp [compare,run]
  | cons i is ih => cases a : f (old.pin i) <;> cases b : f (fresh.pin i) <;> simp [compare,run,a,b,ih,Layout.get] <;> grind

/-- A site change clears every installed flag. A repeated site selection
retains the resident digest slots and their flags. -/
def select (old fresh : Layout 32 m) (mask : Layout 8 m) : Body m :=
  (compare old fresh (mask.link (Product.constant fun _ => false)) (List.finRange 32)).seq
    (fresh.load old (fun i => .pin i) (List.finRange 32))

private theorem left (a : Layout k m) (b : Layout w m) (off : before a b) (f : Frame m) (g : Frame w) :
    a.get (b.put f g)=a.get f := by funext i; simp [Layout.get,Layout.put,off i]

theorem select_eq (old fresh : Layout 32 m) (mask : Layout 8 m) (f : Frame m)
    (distinct : before fresh old) (apart : before fresh mask) :
    run (select old fresh mask) f=some (old.put
      (if ∀ i,old.get f i=fresh.get f i then f else mask.put f (fun _ => false)) (fresh.get f)) := by
  have same : (∀ i∈List.finRange 32,old.get f i=fresh.get f i) ↔ ∀ i,old.get f i=fresh.get f i := by simp
  rw [select,run,compare_eq]
  by_cases eq : ∀ i,old.get f i=fresh.get f i
  · rw [if_pos (same.mpr eq),if_pos eq,Option.bind_some,Layout.load_all fresh old distinct]; rfl
  · rw [if_neg (fun h => eq (same.mp h)),if_neg eq,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some,
      Layout.load_all fresh old distinct]
    simp only [Source.read,left fresh mask apart]

end RegScript.NanoBase.SiteCache
