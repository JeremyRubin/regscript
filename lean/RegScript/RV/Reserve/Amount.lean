import RegScript.RV.Reserve.Counts
import RegScript.RV.Reserve.Lead

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem flags : ∀ b : Byte,
    (rv.signedKey (rv.left b.val 56) < rv.signedKey 0 ↔ ¬b.val < 128) ∧
    (b.val &&& 128 = 0 ↔ b.val < 128) := by decide +kernel

theorem negative (b : Byte) :
    rv.signedKey (rv.left b.val 56) < rv.signedKey 0 ↔ ¬b.val < 128 := (flags b).1

def raw (value : Option Nat) := value.getD (2^64-1)

/-- The packed count uses s11 until the function epilogue restores it. -/
def Held (s t : Registers) := ∀ i, i ≠ 1 → i ≠ 27 → volatile i = false → t i = s i

theorem held {s t : Registers} (h : Restores s t) : Held s t :=
  fun i a _ b => h i a b

theorem Held.put {s t : Registers} {i v : Nat} (h : Held s t) (ok : volatile i = true ∨ i = 27) :
    Held s (RV64.put t i v) := by
  intro j a b c
  rw [RV64.put, if_neg (show j ≠ i by rintro rfl; simp [b,c] at ok)]
  exact h j a b c

/-- The default path adds the physical allowance at 88. An explicit
contribution is already available at 89. Rejection starts at 26. -/
def target : Option (Option Nat) → Nat
  | none => 26
  | some none => 88
  | some (some _) => 89

def Parsed (s : Registers) (m : RAM) (f k : Nat) (answer : Option (Option Nat))
    (run : Trace × RAM) : Prop :=
  ∃ j t after, k ≤ j ∧ run = (execute rv code j (target answer) t).drive after ∧
    Held s t ∧ Scratch f m after ∧
    ∀ v, answer = some v → t 11 = raw v ∧ (∀ n, v = some n → n ≤ blockLimit)

theorem Parsed.reject {s t : Registers} {m after : RAM} {f k j : Nat}
    (fuel : k ≤ j) (hold : Held s t) (keep : Scratch f m after) :
    Parsed s m f k none ((execute rv code j 26 t).drive after) :=
  ⟨j, t, after, fuel, rfl, hold, keep, by simp⟩

theorem Parsed.prepend {s t : Registers} {m after : RAM} {f k : Nat} {answer run}
    (hold : Held s t) (keep : Scratch f m after)
    (done : Parsed t after f k answer run) : Parsed s m f k answer run := by
  obtain ⟨j, u, final, fuel, step, prot, spare, value⟩ := done
  exact ⟨j, u, final, fuel, step, fun i a b c => (prot i a b c).trans (hold i a b c),
    keep.trans spare, value⟩

theorem Parsed.weaken {s : Registers} {m : RAM} {f k j : Nat} {answer run}
    (le : k ≤ j) (done : Parsed s m f j answer run) : Parsed s m f k answer run := by
  obtain ⟨a, b, c, ge, more⟩ := done
  exact ⟨a, b, c, Nat.le_trans le ge, more⟩

private theorem reload (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 115 s =
      .read 4 (a.plus (s 2) 20) fun n =>
        let t := put s 11 (a.signed 32 n)
        if a.signed 32 n = s 23 then execute a code (k+1) 88 t else execute a code k 89 t := by rfl

private theorem loaded {s : Registers} {m : RAM} {f : Nat} {v : Option Nat} (k : Nat)
    (room : f+160 < 2^64) (sp : s 2 = f) (sentinel : s 23 = 2^64-1)
    (word : rv.signed 32 (readLE m 4 (f+20)) = raw v) (cap : ∀ n, v = some n → n ≤ blockLimit) :
    Parsed s m f k (some v) ((execute rv code (k+3) 115 s).drive m) := by
  rw [reload,sp,show rv.plus f 20 = f+20 from Nat.mod_eq_of_lt (by omega),Trace.drive,word,sentinel]
  have ok : Held s (put s 11 (raw v)) := (held (.refl _)).put (.inl rfl)
  cases v with
  | none =>
    rw [if_pos (by rfl)]
    exact ⟨k+1,_,m,by omega,rfl,ok,fun _ _ => rfl,by simp [put,raw]⟩
  | some n =>
    have small := cap n rfl
    unfold blockLimit at small
    rw [if_neg (show raw (some n) ≠ 2^64-1 from show n ≠ 2^64-1 by omega)]
    exact ⟨k,_,m,by omega,rfl,ok,fun _ _ => rfl,by simp [put,raw,cap n rfl]⟩

private theorem checkBanks (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 106 s =
      let n := a.plus (s 27) (2^64-63)
      let t := put s 10 n
      if s 24 < n then execute a code k 115 t else execute a code k 108 t := by rfl

private theorem checkRoutines (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 108 s =
      .read 1 (a.plus (s 2) 54) fun n =>
        let t := put (put s 11 n) 12 (a.plus 0 8)
        if n ≥ a.plus 0 8 then execute a code k 115 t else execute a code k 111 t := by rfl

private theorem escape (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 111 s =
      let x := a.xor (s 10) 7
      let y := a.xor (s 11) 7
      let z := a.join x y
      let t := put (put (put s 10 x) 11 y) 10 z
      if z ≠ 0 then execute a code k 26 t else execute a code k 115 t := by rfl

private theorem pair : ∀ x y : Fin 8,
    rv.join (rv.xor x.val 7) (rv.xor y.val 7) = 0 ↔ x.val = 7 ∧ y.val = 7 := by decide +kernel

private theorem canonical {s : Registers} {m : RAM} {f h : Nat} {v : Option Nat}
    (k : Nat) (n : Byte) (bound : 63 ≤ h ∧ h ≤ 127)
    (room : f+160 < 2^64) (sp : s 2 = f) (sentinel : s 23 = 2^64-1)
    (seven : s 24 = 7) (banks : s 27 = h) (byte : readLE m 1 (f+54) = n.val)
    (word : rv.signed 32 (readLE m 4 (f+20)) = raw v) (cap : ∀ x, v = some x → x ≤ blockLimit) :
    Parsed s m f k (if 7 < h-63 ∨ 8 ≤ n.val ∨ (h-63 = 7 ∧ n.val = 7) then some v else none)
      ((execute rv code (k+12) 106 s).drive m) := by
  have accept (t : Registers) (keep : Held s t) (j : Nat) (enough : k ≤ j) :
      Parsed s m f k (some v) ((execute rv code (j+3) 115 t).drive m) :=
    Parsed.prepend keep (fun _ _ => rfl) (Parsed.weaken enough
      (loaded j room ((keep 2 (by decide) (by decide) rfl).trans sp)
        ((keep 23 (by decide) (by decide) rfl).trans sentinel) word cap))
  rw [checkBanks rv s (k+10),seven,banks,
    show rv.plus h (2^64-63) = h-63 by change (_ + _)%2^64 = _;omega]
  let t := put s 10 (h-63)
  have ht : Held s t := (held (.refl _)).put (.inl rfl)
  by_cases big : 7 < h-63
  · rw [if_pos big,if_pos (.inl big)]
    exact accept t ht (k+7) (by omega)
  rw [if_neg big,checkRoutines rv t (k+7),show t 2 = f from sp,
    show rv.plus f 54 = f+54 from Nat.mod_eq_of_lt (by omega),Trace.drive,byte,
    show rv.plus 0 8 = 8 from rfl]
  let u := put (put t 11 n.val) 12 8
  have hu : Held s u := (ht.put (.inl rfl)).put (.inl rfl)
  by_cases many : 8 ≤ n.val
  · rw [if_pos many,if_pos (.inr (.inl many))]
    exact accept u hu (k+4) (by omega)
  rw [if_neg many,escape rv u (k+3),show u 10 = h-63 from rfl,show u 11 = n.val from rfl]
  have test : rv.join (rv.xor (h-63) 7) (rv.xor n.val 7) = 0 ↔ h-63 = 7 ∧ n.val = 7 :=
    pair ⟨h-63,by omega⟩ ⟨n.val,by omega⟩
  let z := rv.join (rv.xor (h-63) 7) (rv.xor n.val 7)
  let w := put (put (put u 10 (rv.xor (h-63) 7)) 11 (rv.xor n.val 7)) 10 z
  have hw : Held s w := ((hu.put (.inl rfl)).put (.inl rfl)).put (.inl rfl)
  by_cases last : h-63 = 7 ∧ n.val = 7
  · rw [if_neg (show ¬ z ≠ 0 from fun ne => ne (test.mpr last)),if_pos (.inr (.inr last))]
    exact accept w hw k (by omega)
  rw [if_pos (mt test.mp last),if_neg (by omega)]
  exact Parsed.reject (by omega) hw (fun _ _ => rfl)

private theorem status (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 105 s =
      if s 10 = 0 then execute a code k 26 s else execute a code k 106 s := by rfl

theorem extended {s : Registers} {m : RAM} {f h src pos : Nat} {tail : List Byte} {v : Option Nat}
    (k : Nat) (bound : 63 ≤ h ∧ h ≤ 127) (reader : Reader m f src pos tail)
    (sp : s 2 = f) (sentinel : s 23 = 2^64-1) (seven : s 24 = 7) (banks : s 27 = h)
    (word : rv.signed 32 (readLE m 4 (f+20)) = raw v) (cap : ∀ x, v = some x → x ≤ blockLimit) :
    Parsed s m f k (counts h v tail) ((execute rv code (k+29) 101 s).drive m) := by
  obtain ⟨j,t,after,ge,run,hold,keep,ret,fields⟩ := drive_count (k+13) reader sp
  unfold counts
  rw [run,show j=j-13+12+1 by omega,status,ret,if_neg (by omega : ¬h<63)]
  cases tail with
  | nil =>
    rw [if_pos (by rfl)]
    exact Parsed.reject (by omega) (held hold) keep
  | cons n rest =>
    rw [if_neg (by simp)]
    obtain ⟨byte,same⟩ := fields n rest rfl
    exact Parsed.prepend (held hold) keep (Parsed.weaken (by omega : k ≤ j-13)
      (canonical (j-13) n bound reader.room ((hold 2 (by decide) rfl).trans sp)
        ((hold 23 (by decide) rfl).trans sentinel) ((hold 24 (by decide) rfl).trans seven)
        ((hold 27 (by decide) rfl).trans banks) byte (same ▸ word) cap))

end RegScript.RVReserve
