import RegScript.CSource.Header.EffectFrame
import RegScript.CSource.Header.Effects
import RegScript.CSource.Header.Results

namespace RegScript.CSource.HeaderEffects
open Wire

def scan (h : UInt8) (mem : Bytes) (r : Reader) : Option Frame :=
  match kind h with
  | none => some .success
  | some k => (HeaderOrdinary.scanPolicy k mem r).map operands

theorem scan_eq (h : UInt8) {mem : Bytes} {r : Reader} {max : Nat}
    (live : r.Live mem max) (narrow : max < 2^32) :
    scan h mem r = ReleaseEffectFields.control h (r.unread mem) := by
  rw [scan,kind_eq,ReleaseEffectFields.control]
  cases hit : ReleaseEffectFields.kind h with
  | none => rfl
  | some k =>
    simp only [HeaderOrdinary.scanPolicy_eq live narrow,PolicyRead.ordinary_policy live,format h k hit]
    by_cases named : k = 0x23
    · subst k; exact curve _
    · unfold ReleaseEffectFields.frame
      rw [if_neg named,if_pos named]
      exact fixed k 1 _

end RegScript.CSource.HeaderEffects
