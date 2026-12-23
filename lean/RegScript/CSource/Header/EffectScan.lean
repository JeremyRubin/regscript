import RegScript.CSource.Header.Effects
import RegScript.CSource.Header.Results

namespace RegScript.CSource.HeaderEffects
open Wire

/-- The policy scanner reports the kind as part of its observed wire.
Packed control supplies it from the header, leaving only operands. -/
private def operands : Frame → Frame
  | .op args rest => .op args.tail rest
  | other => other

def scan (h : UInt8) (mem : Bytes) (r : Reader) : Option Frame :=
  match kind h with
  | none => some .success
  | some k => (HeaderOrdinary.scanPolicy k mem r).map operands

private theorem fixed (k : UInt8) (n : Nat) (tail : Bytes) :
    (Wire.fixed (n+1) (k::tail)).map operands = Wire.fixed n tail := by
  rw [CPolicyFrame.fixed_prefix,CPolicyFrame.fixed_prefix,List.length_cons]
  by_cases room : n ≤ tail.length <;> simp [room,operands]

private theorem format (h k : UInt8) (hit : ReleaseEffectFields.kind h = some k) :
    (ReleaseFrame.scanPolicyFormat k).toNat = if k = 0x23 then 6 else 1 := by
  have all : ∀ j : Fin 256, let op := (ReleaseEffectFields.kind j.val.toUInt8).getD 19
      (ReleaseFrame.scanPolicyFormat op).toNat = if op = 0x23 then 6 else 1 := by decide +kernel
  simpa [hit] using all ⟨h.toNat,h.toNat_lt⟩

private theorem curve (tail : Bytes) :
    (CPolicyFrame.framed 6 0x23 tail).map operands = ReleaseEffectFields.frame 0x23 tail := by
  cases tail with
  | nil => rfl
  | cons w rest =>
    by_cases named : w = 0
    · subst w
      simp only [CPolicyFrame.framed,ReleaseEffectFields.frame,ne_eq,not_true_eq_false,
        bne_self_eq_false,Bool.false_eq_true,if_false,bind]
      cases read : VM.readCompact rest with
      | none => rfl
      | some pair =>
        obtain ⟨id, suffix⟩ := pair
        simp only [Option.bind_some]
        split
        · rfl
        · rw [show 2+compactWidth id=1+compactWidth id+1 by omega]
          exact fixed _ _ _
    · simp only [CPolicyFrame.framed,ReleaseEffectFields.frame,ne_eq,not_true_eq_false,
        bne_iff_ne,named,not_false_eq_true,if_false,if_true]
      rw [show 2+6*w.toNat=1+6*w.toNat+1 by omega]
      exact fixed _ _ _

theorem curveOperands {input args rest : Bytes}
    (read : ReleaseEffectFields.frame 35 input = some (.op args rest)) :
    ∃ raw, CPolicyFrame.framed 6 35 input = some (.op raw rest) ∧ raw.tail = args := by
  rw [← curve] at read
  obtain ⟨f,hit,eq⟩ := Option.map_eq_some_iff.mp read
  cases f <;> simp [operands] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨_,hit,rfl⟩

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
