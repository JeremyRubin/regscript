import RegScript.NanoShaBlock

namespace RegScript.NanoBase.ShaBlock

private def args (s : Sha256Core.State UInt32) (w : Vector UInt32 16) : Inputs := fun i =>
  if initial : i.val < 8 then #[s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h][i.val]'(by simpa using initial)
  else w[i.val-8]'(by omega)

private def unpack (x : BitVec 256) : Sha256Core.State UInt32 :=
  ⟨⟨x.extractLsb' 224 32⟩, ⟨x.extractLsb' 192 32⟩, ⟨x.extractLsb' 160 32⟩,
   ⟨x.extractLsb' 128 32⟩, ⟨x.extractLsb' 96 32⟩, ⟨x.extractLsb' 64 32⟩,
   ⟨x.extractLsb' 32 32⟩, ⟨x.extractLsb' 0 32⟩⟩

private theorem unpack_encoding (s : Sha256Core.State UInt32) : unpack (encoding s) = s := by
  cases s with
  | mk a b c d e f g h =>
    cases a; cases b; cases c; cases d; cases e; cases f; cases g; cases h
    simp only [encoding, unpack, Sha256Core.State.mk.injEq]
    repeat' apply And.intro
    all_goals
      apply UInt32.toBitVec_inj.mp
      dsimp only
      repeat' first
        | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
        | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      first | rfl | simp


def step (s : Sha256Core.State UInt32) (w : Vector UInt32 16) :=
  unpack (compute (args s w))

theorem step_eq (s : Sha256Core.State UInt32) (w : Vector UInt32 16) :
    step s w = Sha256Core.block (Hash.blockWords Hash.nativeWords) s w.toArray := by
  rw [step, compute_eq, unpack_encoding]
  unfold compression
  congr 1
  apply Array.ext
  · simp [message]
  · intro i _ hi
    simp [message, args, show ¬8+i < 8 by omega]

/-- FIPS padding, big-endian input/output words and inter-block state
are shared with the reference. Every compression invokes the same
closed 256-output bit circuit, including the final padding block. -/
def digest : Bytes → Bytes := Hash.sha256WithBlock step

theorem digest_eq : digest = Hash.sha256 := by
  unfold digest Hash.sha256 Hash.sha256With
  rw [show step = (fun s w => Sha256Core.block (Hash.blockWords Hash.nativeWords) s w.toArray)
      from funext fun s => funext (step_eq s)]

end RegScript.NanoBase.ShaBlock
