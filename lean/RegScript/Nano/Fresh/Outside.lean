import RegScript.Nano.Fresh.Store

namespace RegScript.NanoBase.FreshBank
open OperandFrame

private theorem registers_keep (reg : Fin 15 → Layout w m) (value : Frame w) (order : List (Fin 15))
    (keep : Layout k m) (apart : ∀ i,before keep (reg i)) (f g : Frame m)
    (ran : run (registers reg value order) f=some g) : keep.get g=keep.get f := by
  induction order generalizing f with
  | nil => cases ran; rfl
  | cons i is ih =>
    rw [registers,run,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some] at ran
    apply (ih _ ran).trans
    funext j; simp [Layout.get,Layout.put,apart i j]

/-- Bank installation writes its descriptors, registers and private
scratch. The persistent transaction and cryptographic regions can be
kept across initialization even when every installed bank is used. -/
theorem start_keep (p : Ports n) (cs : Nat) (src : Layout n m) (store : Layout (StoreFrame.size 64 cs) m)
    (scratch : Layout count m) (away : before src scratch) (free : before scratch store) (off : before src store)
    (ext : Layout k m) (skipStore : before ext store) (skipScratch : before ext scratch)
    (f g : Frame m) (ran : run (start p cs src store scratch away free off) f=some g) : ext.get g=ext.get f := by
  obtain ⟨mid,changed,installed⟩ := Option.bind_eq_some_iff.mp ran
  let t := table cs src store scratch away free off
  obtain ⟨out,done_,_,_,keep⟩ := install_eq p t mid
  have eq : out=g := Option.some.inj (done_.symm.trans installed)
  subst g
  apply Eq.trans _ (registers_keep _ _ _ ext (fun i => outside_embedding store _ ext skipStore) f mid changed)
  funext j
  exact keep _ (skipScratch j) (fun i => outside_embedding store (StoreFrame.bankConfig i cs) ext skipStore j)

end RegScript.NanoBase.FreshBank
