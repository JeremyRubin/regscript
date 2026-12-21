import RegScript.Nano.Hashing.CryptoInit
import RegScript.Nano.Signature.State

namespace RegScript.NanoBase.WalkTransaction
open CandidateProbe OperandFrame

/-- These are the exact seven typed cache slots and the no-site marker
expected by the source machine at the first instruction. -/
theorem initial_cache (w : Layout width m) (f : Frame m) :
    SiteCache.physical (site w) (mask w) (slot w) (cacheFrame w f) = ({} : ReleaseMachine.State).cache := by
  let g := cacheFrame w f
  let bits_ : Frame stateWidth := fun j => decide (j.val<32)
  have init : (cacheState w).get g=bits_ := Layout.get_put ..
  have siteBits : (site w).get g=fun _ => true := by
    change (Layout.slice 0 _ : Layout 32 stateWidth).get ((cacheState w).get g)=_
    rw [init];funext j;simp [Layout.get,Layout.slice,bits_,j.isLt]
  have maskBits : (mask w).get g=fun _ => false := by
    change (Layout.slice 32 _ : Layout 8 stateWidth).get ((cacheState w).get g)=_
    rw [init];funext j;simp [Layout.get,Layout.slice,bits_]
  have slotBits (i) : (slot w i).get g=fun _ => false := by
    change (Layout.slice (40+256*i.val) _ : Layout 256 stateWidth).get ((cacheState w).get g)=_
    rw [init];funext j;simp [Layout.get,Layout.slice,bits_];omega
  apply cache_eq_of_view
  change Native.DigestCache.mk _ _ _=Native.DigestCache.mk _ _ _
  rw [Native.DigestCache.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · change (⟨bits ((site w).get g)⟩ : UInt32)=0xffffffff
    rw [siteBits];decide
  · change (⟨bits ((mask w).get g)⟩ : UInt8)=0
    rw [maskBits];decide
  · funext i
    change (SiteCache.view (site w) (mask w) (slot w) g).slots i=_
    rw [SiteCache.slot_eq]
    change (List.ofFn fun k : Fin 32 => octet ((slot w i).get g) (fun j => ⟨8*k.val+j.val,by have := k.isLt;have := j.isLt;omega⟩))=_
    rw [slotBits];rfl

end RegScript.NanoBase.WalkTransaction
