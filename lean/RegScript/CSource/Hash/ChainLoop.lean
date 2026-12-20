import RegScript.CSource.Hash.Algorithms
import RegScript.CSource.Hash.Portable

namespace RegScript.CSource.PortableChain
open RestrictedC.Verifier

/-- The last counter byte is overwritten before the call. Only the
preceding bytes need an invariant across iterations. -/
private structure Counter (width : Nat) (buf : Bytes) : Prop where
  capacity : buf.length = 8
  zeros : buf.take (width-1) = List.replicate (width-1) 0

private def put (buf : Bytes) (width j : Nat) := buf.set (width-1) j.toUInt8

private theorem Counter.store {buf : Bytes} {width : Nat} (ok : Counter width buf) (j : Nat) :
    Counter width (put buf width j) := by
  unfold put
  exact ⟨List.length_set.trans ok.capacity, (List.take_set_of_le (Nat.le_refl _)).trans ok.zeros⟩

private theorem Counter.read {buf : Bytes} {width : Nat} (ok : Counter width buf)
    (lo : 1 ≤ width) (hi : width ≤ 8) (j : Nat) :
    (put buf width j).take width = ChainRound.counter width j := by
  have inside : width - 1 < (put buf width j).length := by
    rw [(ok.store j).capacity]
    omega
  have last := List.take_succ_eq_append_getElem inside
  rw [Nat.sub_add_cancel lo] at last
  rw [last, (ok.store j).zeros, ChainRound.counter_eq _ _ hi]
  exact congrArg (fun b => List.replicate (width-1) 0 ++ [b])
    (List.getElem_set_self (a := j.toUInt8) (l := buf) (i := width-1) inside)

private theorem digest_length {ctx : VM.Context} {parts : List Bytes} {bs : Bytes}
    (hit : Digest.call ctx .sha256 parts = some bs) : bs.length = 32 := by
  obtain ⟨o,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact o.property

private theorem step (ctx : VM.Context) (parts : List Bytes) (width j : Nat)
    (state buf out : Bytes) (used : Bool) (room : parts.length ≤ 62)
    (lo : 1 ≤ width) (hi : width ≤ 8) (size : state.length ≤ 32)
    (ctr : Counter width buf) (space : out.length = 32) :
    round ChainRound.rules ctx parts width state j (ready buf out used) =
      some ((HashExec.digestN ctx (parts ++ [ChainRound.counter width j,current state out used])
        state.length).map (fun bs => ready (put buf width j) (bs ++ out.drop state.length) true)) := by
  have enough : state.length ≤ out.length := by omega
  have args := spans (put buf width j) state out used width
    (by rw [(ctr.store j).capacity]; exact hi) enough
  rw [ctr.read lo hi j] at args
  have inside : width - 1 < buf.length := by rw [ctr.capacity]; omega
  have slots : parts.length + 2 ≤ 64 := by omega
  have last : parts.length + 1 < 64 := by omega
  rw [ChainRound.layout,round]
  simp only [ready,put] at args
  simp only [ready,guard,lo,inside,slots,List.length_cons,List.length_nil,
    and_self,↓reduceIte,pure_bind,args,Option.bind_eq_bind,Option.bind_some]
  unfold HashExec.digestN
  cases hit : Digest.call ctx .sha256 (parts ++ [ChainRound.counter width j,current state out used]) with
  | none => rfl
  | some next =>
    have fit : state.length ≤ next.length := by rw [digest_length hit]; exact size
    simp [fit,enough,install,guard,last,put]

private theorem prefix_length {ctx : VM.Context} {parts : List Bytes} {n : Nat} {bs : Bytes}
    (size : n ≤ 32) (hit : HashExec.digestN ctx parts n = some bs) : bs.length = n := by
  obtain ⟨o,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [List.length_take,digest_length h,Nat.min_eq_left size]

private theorem positive (ctx : VM.Context) (parts : List Bytes) (width first n : Nat)
    (state buf out : Bytes) (used : Bool) (room : parts.length ≤ 62)
    (lo : 1 ≤ width) (hi : width ≤ 8) (size : state.length ≤ 32)
    (ctr : Counter width buf) (space : out.length = 32) :
    loop ChainRound.rules ctx parts width state first (n+1) (ready buf out used) =
      some ((HashExec.rounds ctx parts width state.length first (n+1)
        (current state out used)).map (fun bs => bs ++ out.drop state.length)) := by
  induction n generalizing first buf out used with
  | zero =>
    rw [loop,step _ _ _ _ _ _ _ _ room lo hi size ctr space,HashExec.rounds]
    cases HashExec.digestN ctx (parts ++ [ChainRound.counter width first,current state out used])
      state.length <;> rfl
  | succ n ih =>
    rw [loop,step _ _ _ _ _ _ _ _ room lo hi size ctr space,HashExec.rounds]
    cases hit : HashExec.digestN ctx (parts ++ [ChainRound.counter width first,current state out used])
        state.length with
    | none => rfl
    | some next =>
      have len := prefix_length size hit
      have exactCopy : (next ++ out.drop state.length).length = 32 := by
        rw [List.length_append,List.length_drop,len,space]
        omega
      have nextRound := ih (first+1) (put buf width first) (next ++ out.drop state.length) true
        (ctr.store first) exactCopy
      rw [current,if_pos rfl,List.take_left' len,List.drop_left' len] at nextRound
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      exact nextRound

/-- With equal endpoints the helper succeeds without writing the output.
The caller must forward the input state instead of reading that buffer. -/
theorem empty (ctx : VM.Context) (parts : List Bytes) (width first : Nat)
    (state out : Bytes) (room : parts.length ≤ 62) (limit : first ≤ 255) :
    (Clang.read Hash.importedDigestChain).bind (run ctx parts width first first state out) =
      some (some out) := by
  rw [loaded _ _ _ _ _ _ _ (by omega) (by omega),setup_eq _ _ room,Nat.sub_self]
  rfl

/-- The untouched suffix may have any contents. The outer result
distinguishes a failed digest from an invalid load, store or call. -/
theorem digest_chain (ctx : VM.Context) (parts : List Bytes) (width first stop : Nat)
    (state out : Bytes) (room : parts.length ≤ 62) (lo : 1 ≤ width) (hi : width ≤ 8)
    (size : state.length ≤ 32) (space : out.length = 32) (start : first < stop)
    (limit : stop ≤ 255) :
    (Clang.read Hash.importedDigestChain).bind (run ctx parts width first stop state out) =
      some ((HashExec.rounds ctx parts width state.length first (stop-first) state).map
        (fun bs => bs ++ out.drop state.length)) := by
  have ctr : Counter width (List.replicate 8 0) := by
    refine ⟨List.length_replicate,?_⟩
    rw [List.take_replicate,Nat.min_eq_left (by omega : width-1 ≤ 8)]
  rw [loaded _ _ _ _ _ _ _ (by omega) (by omega),setup_eq _ _ room,Option.bind_some,
    show stop-first = stop-first-1+1 by omega]
  exact positive _ _ _ _ _ _ _ _ false room lo hi size ctr space

private theorem result_length {ctx : VM.Context} {parts : List Bytes} {width size first n : Nat}
    {state result : Bytes} (fits : size ≤ 32) (len : state.length = size)
    (hit : HashExec.rounds ctx parts width size first n state = some result) :
    result.length = size := by
  induction n generalizing first state with
  | zero => rw [HashExec.rounds,Option.some.injEq] at hit; exact hit ▸ len
  | succ n ih =>
    rw [HashExec.rounds] at hit
    obtain ⟨next,got,more⟩ := Option.bind_eq_some_iff.mp hit
    exact ih (prefix_length fits got) more

/-- The positive-round caller observes only the bytes it requested. -/
def execute (ctx : VM.Context) (parts : List Bytes) (width first stop : Nat)
    (state : Bytes) : Option Bytes := do
  let out ← ((Dispatch.lookup "digest_chain").bind
    (run ctx parts width first stop state (List.replicate 32 0))).join
  return out.take state.length

theorem execute_eq (ctx : VM.Context) (parts : List Bytes) (width first stop : Nat)
    (state : Bytes) (room : parts.length ≤ 62) (lo : 1 ≤ width) (hi : width ≤ 8)
    (size : state.length ≤ 32) (start : first < stop) (limit : stop ≤ 255) :
    execute ctx parts width first stop state =
      HashExec.rounds ctx parts width state.length first (stop-first) state := by
  rw [execute,← program,digest_chain _ _ _ _ _ _ _ room lo hi size List.length_replicate start limit]
  cases hit : HashExec.rounds ctx parts width state.length first (stop-first) state with
  | none => rfl
  | some result =>
    change some ((result ++ _).take state.length) = some result
    rw [List.take_left' (result_length size rfl hit)]

end RegScript.CSource.PortableChain
