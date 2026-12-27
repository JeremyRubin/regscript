import Libc.Code
import Verifier

/-! Embed the verifier and memory routines in a single flat image.
The allocation slots have no executable implementation in this image. -/
namespace RegScript.RV64.SailProof.Libc

open LeanRV64D.Defs LeanRV64D.Functions

noncomputable section

private def gap : List Nat :=
  List.replicate (Verifier.dataAddress - origin - Verifier.text.length) 0 ++ Verifier.rodata ++
  List.replicate (Verifier.memcpy - Verifier.dataAddress - Verifier.rodata.length) 0

def linked : List Nat := (Verifier.text ++ gap) ++ words.flatMap Verifier.little

private theorem bytes_length (ws : List Nat) :
    (ws.flatMap Verifier.little).length = 4*ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    change 4 + _ = _
    omega

private theorem aligned : (Verifier.text ++ gap).length = 4*49152 := by
  have len : Verifier.text.length = 4*9313 := by
    rw [Verifier.text, bytes_length, Verifier.word_count]
  have fit := Verifier.layout.2.2.1
  simp only [gap, List.length_append, List.length_replicate, len]
  unfold Verifier.memcpy Verifier.dataAddress origin at *
  omega

/-- The embedding places callbacks beyond both linked sections. -/
def External (pc : Nat) : Prop := origin + linked.length ≤ address pc

theorem External.afterText {pc : Nat} (h : External pc) : Verifier.code.length ≤ pc := by
  rw [Verifier.code_length]
  rw [External, linked, List.length_append, aligned] at h
  unfold address at h
  omega

private def located (bytes : List Nat) (start n : Nat) (i : Insn) (w : Nat) :=
  (loadLinked bytes start)[n]? = some i ∧ wordAt bytes n = some w

private theorem skip (a b c d : Nat) (rest : List Nat) (start n : Nat) (i : Insn) (w : Nat) :
    located (a::b::c::d::rest) start (n+1) i w ↔ located rest (start+1) n i w := by
  rfl

private theorem suffix {ws : List Nat} {start n w : Nat} {i : Insn}
    (ok : located (ws.flatMap Verifier.little) start n i w) (extra : List Nat) :
    located (ws.flatMap Verifier.little ++ extra) start n i w := by
  induction ws generalizing n start with
  | nil => cases ok.1
  | cons x xs ih =>
    cases n with
    | zero => exact ok
    | succ n => exact ih (start := start+1) (n := n) ok

private theorem offset {n : Nat} (pre : List Nat) (len : pre.length = 4*n)
    (post : List Nat) (start pc w : Nat) (i : Insn) :
    located (pre ++ post) start (n+pc) i w ↔ located post (start+n) pc i w := by
  induction n generalizing pre start with
  | zero =>
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at len
    simp [len]
  | succ n ih =>
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ := pre <;>
      simp only [List.length_nil, List.length_cons] at len <;> try omega
    rw [Nat.succ_add, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        skip, ih rest (by omega), show start+1+n = start+n.succ by omega]

private theorem atWord {ws : List Nat} {start n w : Nat}
    (h : ws[n]? = some w) (small : w < 2^32) :
    located (ws.flatMap Verifier.little) start n (decodeLinked (start+n) w) w := by
  induction n generalizing ws start with
  | zero =>
    cases ws with
    | nil => contradiction
    | cons x xs =>
      obtain rfl := Option.some.inj h
      refine ⟨by rw [Verifier.load_word x start xs small]; rfl, ?_⟩
      change some (x % 256 + x / 256 % 256 * 256 + x / 65536 % 256 * 65536 +
        x / 16777216 * 16777216) = some x
      congr 1
      omega
  | succ n ih =>
    cases ws with
    | nil => contradiction
    | cons x xs =>
      rw [show start+n.succ = start+1+n by omega]
      exact ih (start := start+1) (ws := xs) h

private theorem extendFetch {s : Cpu} {i : Insn} {op : instruction}
    (step : Fetch loadLinked Verifier.text s i op) : Fetch loadLinked linked s i op := by
  obtain ⟨pc,w,bound,reg,lookup,conv,raw,enc,dec⟩ := step
  have loc : located (Verifier.words.flatMap Verifier.little) 0 pc i w := ⟨lookup,raw⟩
  have atPC := suffix loc (gap ++ words.flatMap Verifier.little)
  rw [linked, List.append_assoc]
  exact ⟨pc,w,bound,reg,atPC.1,conv,atPC.2,enc,dec⟩

theorem lift {s t : Cpu} {n : Nat} (steps : Link.Runs Verifier.text n s t) :
    Link.Runs linked n s t := by
  induction steps with
  | last fetch exec => exact .last (extendFetch fetch) exec
  | more fetch exec _ ih => exact .more (extendFetch fetch) exec ih

theorem hit {domain : Nat → Prop} {s : Cpu} {fuel pc : Nat} {w : Registers} {m : RAM}
    (start : Link.AtPC Verifier.text domain s fuel pc w m) :
    Link.AtPC linked domain s fuel pc w m := by
  obtain ⟨t,steps,done⟩ := start
  exact ⟨t,lift steps,done⟩

private def Checked : Nat → List Nat → Prop
  | _, [] => True
  | pc, w::ws =>
    w < 2^32 ∧
    (if 49156 ≤ pc ∧ pc < 49160 then True else Agrees pc (decodeLinked pc w) w) ∧
    Checked (pc+1) ws

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checked : Checked 49152 words := by
  roundTrip
  all_goals decide +kernel

private theorem lookup {ws : List Nat} {base n w : Nat}
    (ok : Checked base ws) (pos : ws[n]? = some w)
    (code : ¬(49156 ≤ base+n ∧ base+n < 49160)) :
    w < 2^32 ∧ Agrees (base+n) (decodeLinked (base+n) w) w := by
  induction ws generalizing base n with
  | nil => contradiction
  | cons x xs ih =>
    cases n with
    | zero =>
      obtain rfl := Option.some.inj pos
      have good := ok.2.1
      rw [if_neg (show ¬(49156 ≤ base ∧ base < 49160) from code)] at good
      exact ⟨ok.1,good⟩
    | succ n =>
      rw [show base+n.succ = base+1+n by omega] at code ⊢
      exact ih ok.2.2 pos code

theorem fetch {s : Cpu} {r : Registers} {pc : Nat} {i : Insn}
    (ready : Ready s r (ptr pc)) (atPC : libraryInsn pc = some i) :
    address (pc+1) < 2^64 ∧
    ∃ op, toSail pc i = some op ∧ Fetch loadLinked linked s i op := by
  unfold libraryInsn at atPC
  split at atPC
  · contradiction
  rename_i valid
  obtain ⟨w,pos,rfl⟩ := Option.map_eq_some_iff.mp atPC
  have index : 49152 + (pc-49152) = pc := by omega
  have proof := lookup checked pos (by omega)
  rw [index] at proof
  obtain ⟨small,enc,dec⟩ := proof
  have loc : located linked 0 pc (decodeLinked pc w) w := by
    have raw := atWord (start := 49152) pos small
    rw [index] at raw
    have full := (offset _ aligned _ 0 (pc-49152) w (decodeLinked pc w)).mpr raw
    rw [index] at full
    exact full
  have bound : pc-49152 < words.length := (List.getElem?_eq_some_iff.mp pos).choose
  have count : words.length = 45 := by decide
  have fits : address (pc+1) < 2^64 := by unfold address origin; omega
  cases eq : toSail pc (decodeLinked pc w) with
  | none => simp [eq] at dec
  | some op =>
    simp only [eq] at dec
    exact ⟨fits,op,rfl,pc,w,by unfold address at *; omega,read_of_get ready.here,loc.1,
      eq,loc.2,enc.at_state ready.toProfile eq,fun rest => dec s rest ready.toProfile⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Libc
