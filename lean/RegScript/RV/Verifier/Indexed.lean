import RegScript.RV.Verifier.Code
import RegScript.RV.Transfer

/-! Fetch a single instruction directly from the linked verifier's
128-word blocks. This avoids reducing the entire preceding text for
each instruction in a concrete segment proof. -/
namespace RegScript.RV64.Verifier.Indexed

/-- All but the last block have the same width. -/
private def regular : List (List Nat) → Bool
  | [] => true
  | b :: bs => b.length ≤ 128 && (b.length == 128 || bs.isEmpty) && regular bs

set_option maxRecDepth 65536 in
private theorem shape : regular blocks := by decide +kernel

private def lookup (bs : List (List Nat)) (pc : Nat) : Option Nat :=
  bs[pc/128]?.bind fun b => b[pc%128]?

private theorem lookup_eq (bs : List (List Nat)) (ok : regular bs) (i : Nat) :
    bs.flatten[i]? = lookup bs i := by
  induction bs generalizing i with
  | nil => simp [lookup]
  | cons b bs ih =>
    simp only [regular, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff,
      decide_eq_true_eq] at ok
    rw [List.flatten_cons]
    by_cases lo : i < 128
    · simp only [lookup, Nat.div_eq_of_lt lo, Nat.mod_eq_of_lt lo, List.getElem?_cons_zero,
        Option.bind_some]
      rcases ok.1.2 with len | rfl
      · exact List.getElem?_append_left (by omega)
      · simp
    have shifted : i/128 = (i-128)/128 + 1 := by omega
    have lowBits : i%128 = (i-128)%128 := by omega
    rw [List.getElem?_append_right (by omega)]
    simp only [lookup, shifted, List.getElem?_cons_succ, lowBits]
    rcases ok.1.2 with len | rfl
    · rw [len]
      exact ih ok.2 _
    · simp

/-- Use the loader on one word, including its high-byte bound check. -/
private def decodeWord (pc w : Nat) : Option Insn :=
  (loadLinked (little w) pc).head?

private theorem load_get (ws : List Nat) (pc i : Nat) :
    (loadLinked (ws.flatMap little) pc)[i]? = ws[i]?.bind (decodeWord (pc+i)) := by
  induction ws generalizing pc i with
  | nil => cases i <;> rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (loadLinked (ws.flatMap little) (pc+1))[i]? = ws[i]?.bind (decodeWord _)
      rw [ih, show pc+1+i = pc+(i+1) by omega]

/-- Every index, including those past the final partial block, agrees
with lookup in the full list of decoded instructions. -/
def fetch (pc : Nat) := (lookup blocks pc).bind (decodeWord pc)

theorem fetch_eq (pc : Nat) : code[pc]? = fetch pc := by
  rw [code, text, load_get, Nat.zero_add, words, lookup_eq _ shape]
  rfl

def replay (op : Alu) : Nat → Nat → Registers → Trace
  | 0, pc, r => .tail (address pc) r
  | n+1, pc, r =>
    match fetch pc with
    | none => .fault
    | some i => linkedStep op code.length i pc r (replay op n)

/-- The same trace for every fuel, register file and arithmetic model. -/
theorem replay_eq : runSegment code = replay := by
  funext op n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext pc r
    rw [runSegment, fetch_eq, ih, replay]
    rfl

def direct (pc : Nat) : Option Nat :=
  match fetch pc, fetch (pc+1) with
  | some (.mk .auipc 1 0 hi), some (.mk .jalr 1 1 lo) =>
    some (jalrTarget (auipc (address pc) hi) lo)
  | _, _ => none

theorem direct_eq : Replay.callTarget code = direct := by
  funext pc
  rw [Replay.callTarget, fetch_eq, fetch_eq, direct]
  rfl

end RegScript.RV64.Verifier.Indexed
