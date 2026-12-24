import Link.Leaf
import RegScript.RVPrefixMemory

/-! Lift read_prefix's full memory transcript into the linked Sail
  proof. Cover the optional padding-byte load even when it rejects. -/
namespace RegScript.RV64.SailProof.ZstdOp

open RVPrefix
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {p tape base k a v size minimum tag : Nat}
  {body : List Byte}

private theorem checkedMapped (input : Mapped domain 16 p)
    (bytes : Mapped domain body.length base)
    (mem : Event.read k a v ∈ checkedEvents p tape base size minimum body) :
    Mapped domain k a := by
  unfold checkedEvents at mem
  split at mem
  · contradiction
  simp only [List.mem_cons, reduceCtorEq, false_or] at mem
  split at mem
  · contradiction
  unfold scheduleEvents at mem
  dsimp only at mem
  split at mem
  · contradiction
  simp only [List.mem_cons, reduceCtorEq, false_or, Event.read.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩ | more
  · exact fun i lo hi => input i lo (by omega)
  split at more
  · contradiction
  simp only [List.mem_singleton, Event.read.injEq] at more
  obtain ⟨rfl,rfl,rfl⟩ := more
  exact fun i lo hi => bytes i (by omega) (by omega)

private theorem lengthMapped (input : Mapped domain 16 p)
    (bytes : Mapped domain (body.length+1) base)
    (mem : Event.read k a v ∈ lengthEvents p tape base tag body) :
    Mapped domain k a := by
  unfold lengthEvents at mem
  split at mem
  · simp only [List.mem_cons, reduceCtorEq, false_or, Event.read.injEq] at mem
    simp only [List.length_cons] at bytes
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | more
    all_goals first
      | exact fun i lo hi => bytes i (by omega) (by omega)
      | exact checkedMapped input (fun i lo hi => bytes i (by omega) (by omega)) more
  · simp only [List.mem_cons, reduceCtorEq, false_or, Event.read.injEq] at mem
    simp only [List.length_cons] at bytes
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | more
    all_goals first
      | exact fun i lo hi => bytes i (by omega) (by omega)
      | exact checkedMapped input (fun i lo hi => bytes i (by omega) (by omega)) more
  contradiction

private theorem prefixMapped (input : Mapped domain 16 p)
    (bytes : Mapped domain body.length base) (tape k a v : Nat)
    (mem : Event.read k a v ∈ events body p tape base) : Mapped domain k a := by
  rw [events.eq_def, List.mem_cons, Event.read.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩ | mem
  · exact fun i lo hi => input i lo (by omega)
  split at mem
  · contradiction
  rw [List.mem_cons, Event.read.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩ | mem
  · exact fun i lo hi => input i (by omega) (by omega)
  split at mem
  · contradiction
  cases body with
  | nil => contradiction
  | cons b bs =>
    simp only [List.mem_cons, reduceCtorEq, false_or, Event.read.injEq] at mem
    rw [List.length_cons] at bytes
    rcases mem with ⟨rfl,rfl,rfl⟩ | more
    · exact fun i lo hi => bytes i lo (by omega)
    unfold tagEvents at more
    split at more
    · contradiction
    split at more
    · simp at more
    exact lengthMapped input bytes more

def prefixResult (base : Nat) (body : List Byte) :=
  if base = 0 then 0 else value (Zstd.Native.readPrefix body)

theorem runPrefix {text : List Nat} {s : Cpu} {w : Registers} {m : RAM}
    {reader ret fuel : Nat} (leaf : Link.Leaf text reader readPrefixBytes)
    (hit : Link.AtPC text domain s fuel reader w m) (link : w 1 = address ret)
    (cursor : w 10 = p) (out : w 11 = tape)
    (record : p+16 ≤ 2^64) (output : tape+8 ≤ 2^64) (room : base+body.length < 2^64)
    (apart : p+16 ≤ tape ∨ tape+8 ≤ p)
    (bytes : p+16 ≤ base ∨ base+body.length ≤ p)
    (dst : tape+8 ≤ base ∨ base+body.length ≤ tape)
    (input : Mapped domain 16 p) (data : Mapped domain body.length base)
    (source : readLE m 8 p = base) (len : readLE m 8 (p+8) = body.length)
    (backing : ∀ i b, body[i]? = some b → (m (base + i)).toNat = b.toNat) :
    let a := applyStores (events body p tape base) m
    (∀ i, (i < p ∨ p+16 ≤ i) → (i < tape ∨ tape+8 ≤ i) → a i = m i) ∧
      ∃ t, Preserved w t ∧ t 10 = prefixResult base body ∧
        Link.AtPC text domain s (fuel+81) ret t a := by
  obtain ⟨cpu, steps, entry, ram⟩ := hit
  have run := call_read_prefix w body record output room
  rw [call, put_same cursor, put_same out] at run
  obtain ⟨ok, keep⟩ := memory body p tape base room apart bytes dst source len backing
  obtain ⟨t, same, result, cpu', more, final⟩ :=
    leaf.invoke entry ram link run ok (prefixMapped input data tape)
  exact ⟨keep, t, same, result, cpu', steps.append more, final⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
