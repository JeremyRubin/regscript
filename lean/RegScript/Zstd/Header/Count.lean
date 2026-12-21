import RegScript.Zstd.Header.Fse

namespace RegScript.Zstd.Header.Fse
open RestrictedC (builtinLog2 highBit_eq)
open RestrictedC.Verifier (Stmt)
open Prefix (checked)
open ZstdFse (readCount readCount_bound threshold radix tailSlot)

/-- The two trailing statements store the frequency and either debit
the remaining mass or enter the zero run. -/
abbrev Store := Header → Nat → List Stmt → Reply

private def increment (s : Scope) (delta : RestrictedC.Verifier.Expr) (value : Nat) : Option Nat := do
  checked 32 (value + (← word s delta))

private def extendCount (input : ByteArray) (log : Nat) (s : Scope)
    (h : Header) (value : Nat) (next : Header → Nat → Reply) : Stmt → Reply
  | .block [.declare [⟨"extra","unsigned int",none,none,false⟩],
      .branch failed no .absent,
      .branch test (.eval (.update "+=" "unsigned int" "unsigned int"
        (.var "value" "unsigned int") delta)) .absent] => do
    read input h (← fieldWidth s "extra" failed) (failure (some log) no) fun t extra =>
      let scope := {s with extra := some extra}
      branch scope (do next t (← increment scope delta value)) (next t value) test
  | _ => none

def decode (input : ByteArray) (alphabet log : Nat) (s : State) (next : Store) : Stmt → Reply
  | .block (.branch full no .absent ::
      .declare [⟨"width","unsigned int",some w,none,false⟩] ::
      .declare [⟨"threshold","unsigned int",some cut,none,false⟩] ::
      .declare [⟨"value","unsigned int",none,none,false⟩] ::
      .branch failed bad .absent :: .branch more extra .absent :: tail) =>
    let scope : Scope :=
      {count := some s.freq.size,alphabet := some alphabet,remaining := some s.remaining}
    branch scope (failure (some log) no) (do
      let width ← word scope w
      let scope := {scope with width := some width}
      let limit ← word scope cut
      let scope := {scope with threshold := some limit}
      read input s.h (← fieldWidth scope "value" failed) (failure (some log) bad) fun h low =>
        let scope := {scope with value := some low}
        branch scope (extendCount input log scope h low (fun t v => next t v tail) extra)
          (next h low tail) more) full
  | _ => none

def body : Stmt :=
  match rest with
  | .whileLoop _ stmt :: _ => stmt
  | _ => .absent

def effects : List Stmt :=
  match body with
  | .block xs => xs.drop 6
  | _ => []

set_option maxRecDepth 16384
set_option maxHeartbeats 300000

private def widthOf (r : Nat) := (checked 32 (r+1)).bind builtinLog2.eval

private def limitOf (r w : Nat) :=
  ((shift 2 w).bind fun n => sub n r).bind fun n => sub n 2

private def adjust (w limit low : Nat) :=
  ((shift 1 w).bind fun n => sub n limit).bind fun n => checked 32 (low+n)

private theorem step (input : ByteArray) (alphabet log : Nat) (s : State) (next : Store) :
    decode input alphabet log s next body =
      if s.freq.size ≥ alphabet then reject (some log) else
        (widthOf s.remaining).bind fun w =>
          (limitOf s.remaining w).bind fun limit =>
            read input s.h w (reject (some log)) fun h low =>
              if low ≥ limit then
                read input h 1 (reject (some log)) fun t extra =>
                  if extra = 0 then next t low effects else
                    (adjust w limit low).bind fun value => next t value effects
              else next h low effects := by
  rfl

def count (input : ByteArray) (pos r : Nat) : Option (Nat × Nat) := do
  let w := (r+1).log2
  let low ← forward bitRead input pos w
  let more := decide (threshold r ≤ low)
  (if more then forward bitRead input (pos+w) 1 else some 0).bind fun extra =>
    some (readCount r low (extra != 0),pos+w+more.toNat)

private theorem arithmetic {r : Nat} (live : 0 < r) (room : r ≤ 512) :
    let w := (r+1).log2
    w ≤ 10 ∧ widthOf r = some w ∧ limitOf r w = some (threshold r) ∧
    ∀ low < radix r, adjust w (threshold r) low = some (low + (radix r - threshold r)) := by
  have fits : r+1 < 2^32 := by omega
  have size : radix r ≤ r+1 := Nat.log2_self_le (Nat.succ_ne_zero _)
  have small : (r+1).log2 < 10 :=
    (Nat.log2_lt (Nat.succ_ne_zero _)).mpr (by omega)
  have ⟨enough,limit,_,_⟩ := readCount_bound live (show 0 < radix r from Nat.two_pow_pos _) false
  have two : 2 * radix r < 2^32 := by omega
  have half : radix r < 2^32 := by omega
  refine ⟨Nat.le_of_lt small,?_,?_,?_⟩
  · rw [widthOf,checked,if_pos fits,Option.bind_some]
    exact (highBit_eq (by omega) fits).1
  · have a : r ≤ 2 * radix r := by omega
    have b : 2 ≤ 2 * radix r - r := by omega
    simp [limitOf,shift,sub,checked,guard,Nat.shiftLeft_eq,← show radix r = 2^(r+1).log2 by rfl,
      show (r+1).log2 < 32 by omega,two,a,b,threshold]
  · intro low valid
    have sum : low + (radix r - threshold r) < 2^32 := by omega
    simp [adjust,shift,sub,checked,guard,Nat.one_shiftLeft,← show radix r = 2^(r+1).log2 by rfl,
      show (r+1).log2 < 32 by omega,half,limit,sum]

/-- The complete count read, including the optional high bit, is
performed before any frequency store. -/
theorem decode_eq (input : ByteArray) (alphabet log pos r : Nat)
    (freq : Array Int) (nonzero : Nat) (next : Store)
    (valid : pos ≤ input.size*8) (live : 0 < r) (room : r ≤ 512) :
    decode input alphabet log ⟨headerAt input pos,r,freq,nonzero⟩ next body =
      if freq.size ≥ alphabet then reject (some log) else
        match count input pos r with
        | none => reject (some log)
        | some (value,stop) => next (headerAt input stop) value effects := by
  obtain ⟨small,width,limit,delta⟩ := arithmetic live room
  rw [step]
  dsimp only
  rw [width,Option.bind_some,limit,Option.bind_some,
    read_eq input pos _ _ _ valid small]
  let w := (r+1).log2
  let low := bitRead input pos w
  have hw : (r+1).log2 = w := rfl
  have hl : bitRead input pos w = low := rfl
  have fits : low < radix r := bitRead_bound ..
  by_cases enough : pos + w ≤ input.size * 8
  · rw [if_pos enough]
    by_cases more : threshold r ≤ low
    · rw [if_pos more,read_eq input _ 1 _ _ enough (by decide)]
      by_cases extra : pos+w+1 ≤ input.size * 8
      · rw [if_pos extra]
        by_cases zero : bitRead input (pos+w) 1 = 0
        · simp [count,forward,guard,readCount,more,zero,enough,extra,hw,hl]
        · rw [if_neg zero,delta low fits,Option.bind_some]
          simp [count,forward,guard,readCount,more,zero,enough,extra,hw,hl]
      · simp [count,forward,guard,more,enough,extra,hw,hl]
        intro _
        rfl
    · simp [count,forward,guard,more,enough,hw,hl,readCount]
  · simp [count,forward,guard,enough,hw]
    intro _
    rfl

theorem count_bound {input pos r v stop} (live : 0 < r)
    (ok : count input pos r = some (v,stop)) :
    stop ≤ input.size*8 ∧ v ≤ r+1 ∧ v - 1 + tailSlot v ≤ r := by
  simp only [count,bind,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨low,read,extra,last,rfl,rfl⟩ := ok
  simp [forward,guard,Option.bind_eq_some_iff] at read
  obtain ⟨enough,rfl⟩ := read
  have ⟨_,_,bound,debit⟩ := readCount_bound live
    (bitRead_bound input pos (r+1).log2) (extra != 0)
  refine ⟨?_,bound,debit⟩
  split at last
  · rename_i yes
    rw [yes]
    simp [forward,guard,Option.bind_eq_some_iff] at last
    exact last.1
  · rename_i no
    rw [Bool.eq_false_iff.mpr no]
    exact enough

end RegScript.Zstd.Header.Fse
