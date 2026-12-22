import RegScript.CSourceBaseHashVector
import RegScript.CSourceBaseValueJoinBits
import RegScript.CHashRounds

namespace RegScript.CSource.HashExec
open VM MixedExec

private def costLines (width : Nat) := [
  "static size_t chain_work(size_t prefix, size_t parts, unsigned int width, unsigned int size, unsigned int rounds) {",
  "    size_t setup = 1 + units(parts + 2, " ++ toString width ++ ");",
  "    return rounds ? setup + prefix / 64 + rounds * blocks(prefix % 64 + width + size) : setup;",
  "}"]

private def costBody : {n : Nat // (cHandlerLines! "hash.c" "chain_work") = costLines n} :=
  ⟨8, by decide +kernel⟩

/-- The accelerated callback may be installed by the embedding. Its
contract concerns only the digest iterations after the VM prechecks. -/
abbrev ChainHost := List Bytes → Bytes → Nat → Nat → Nat → Option Bytes

def ChainFaithful (ctx : Context) (backend : Option ChainHost) : Prop :=
  ∀ h, backend = some h → ∀ (parts : List Bytes) (state : Bytes) (first stop width : Nat),
    0 < width → width ≤ 8 → 0 < state.length → state.length ≤ 32 → first < stop → stop ≤ 255 →
      h parts state first stop width = chainRounds ctx parts.flatten width state.length first (stop-first) state

private def compute (ctx : Context) (backend : Option ChainHost) (parts : List Bytes) (state : Bytes)
    (first stop width : Nat) : Option Bytes :=
  if stop-first = 0 then some state else
    match backend with
    | some h => h parts state first stop width
    | none => rounds ctx parts width state.length first (stop-first) state

private theorem compute_eq (ctx : Context) (backend : Option ChainHost) (faithful : ChainFaithful ctx backend)
    (parts : List Bytes) (state : Bytes) (first stop width : Nat) (w1 : 0 < width)
    (w8 : width ≤ 8) (sz : 0 < state.length) (sz32 : state.length ≤ 32)
    (lo : first ≤ stop) (hi : stop ≤ 255) :
    compute ctx backend parts state first stop width =
      chainRounds ctx parts.flatten width state.length first (stop-first) state := by
  unfold compute
  split
  · rename_i zero; rw [zero]; rfl
  · rename_i nonzero
    cases backend with
    | some h => exact faithful h rfl parts state first stop width w1 w8 sz sz32 (by omega) hi
    | none => exact rounds_eq _ _ _ _ _ _ _ w1 w8 (by omega)

private def chainCost (abi : Charge.SizeABI) (pre count width size n : Nat) :=
  let setup := 1 + Charge.spanUnits abi (count+2) costBody.val
  if n = 0 then setup else setup + pre/64 + n * Digest.blocks abi (pre%64+width+size)

private theorem chainCost_eq (abi : Charge.SizeABI) (pre count width size n : Nat)
    (parts : count ≤ 62) (w : width ≤ 8) (sz : size ≤ 32) :
    chainCost abi pre count width size n = let setup := 1 + units (count+2)
      if n == 0 then setup else setup + pre/64 + n * VM.blocks (pre%64+width+size) := by
  have cost := Digest.blocks_eq abi (pre%64+width+size) (by omega)
  simp [chainCost, costBody, Charge.spanUnits_eq abi _ (by omega : count+2 ≤ 520), cost, VM.blocks]

def chainWith (backend : Option ChainHost) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (dst : Nat) : Option (State σ) := do
  let (state,r) ← BaseValue.operand e.fetch e s ord s.code
  let (startBytes,r) ← BaseValue.operand e.fetch e s ord r
  let (stop,r) ← Reader.byte? e.program r
  let (packed,code) ← Reader.byte? e.program r
  let first ← (readInteger startBytes).map UInt64.toNat
  let (parts, done) ← Segments.call e {s with code} ord
  let width := counterWidth packed
  let size := nodeSize packed
  let n := totalLength e.abi parts
  guard (parts.length ≤ HashChain.rules.parts ∧ n+width+size ≤ 1024 ∧ state.length = size ∧ first ≤ stop.toNat)
  let paid ← BaseValue.pay done (chainCost e.abi n parts.length width size (stop.toNat-first))
  let out ← compute e.ctx backend parts state first stop.toNat width
  BaseValue.put e paid done.code dst out

def chain (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) :=
  chainWith none e s ord dst

private theorem resolved (e : Env σ) (ord : Option UInt8) (dst : Nat)
    (src addr stop packed count : UInt8) (sels state start : Bytes) (st : Machine)
    (ss : st.source (ord.map UInt8.toNat) src = some state)
    (sa : st.source (ord.map UInt8.toNat) addr = some start) :
    VM.chain e.ctx (ord.map UInt8.toNat) dst src addr stop packed count sels st = (do
      let first ← (readInteger start).map UInt64.toNat
      let (parts, done) ← VM.segments st (ord.map UInt8.toNat) count sels
      let width := counterWidth packed
      let size := nodeSize packed
      let n := parts.flatten.length
      guard (parts.length ≤ 62 ∧ n+width+size ≤ 1024 ∧ state.length = size ∧ first ≤ stop.toNat)
      let paid ← done.debit (chainCost e.abi n parts.length width size (stop.toNat-first))
      let out ← chainRounds e.ctx parts.flatten width size first (stop.toNat-first) state
      paid.write dst out) := by
  rw [readInteger_eq]
  have w1 : 0 < counterWidth packed := by rw [width_eq]; omega
  have bound := packed.toNat_lt
  have w8 : counterWidth packed ≤ 8 := by rw [width_eq]; omega
  have sz32 : nodeSize packed ≤ 32 := by rw [node_eq]; omega
  have le := Nat.pow_le_pow_right (n := 256) (by decide) w1
  have endFits : stop.toNat ≤ 256^counterWidth packed := by have := stop.toNat_lt; omega
  simp only [VM.chain, ss, sa, bind, Option.bind_some, ← width_eq, ← node_eq,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, endFits, and_true]
  by_cases short : start.length ≤ 8
  · simp only [short, ↓reduceIte, and_true, Option.bind_some]
    cases sig : VM.segments st (ord.map UInt8.toNat) count sels with
    | none =>
      by_cases valid : state.length = nodeSize packed ∧ unsigned start ≤ stop.toNat <;>
        simp [guard, valid, failure]
    | some pair =>
      obtain ⟨parts,done⟩ := pair
      simp only [Option.bind_some]
      by_cases stateOk : state.length = nodeSize packed <;> by_cases first : unsigned start ≤ stop.toNat
      all_goals try (solve | simp [guard, stateOk, first, failure])
      by_cases countOk : parts.length ≤ 62
      · have slots : parts.length+2 ≤ 64 := by omega
        simp [guard, slots, stateOk, first, countOk, chainCost_eq _ _ _ _ _ _ countOk w8 sz32, failure]
      · have slots : ¬parts.length+2 ≤ 64 := by omega
        simp [guard, slots, countOk, stateOk, first, failure]
  · simp [short, guard, failure]

theorem chainWith_eq (backend : Option ChainHost) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (header src addr stop packed count : UInt8) (sels : Bytes) (family : header.toNat / 16 = 14)
    (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (faithful : ChainFaithful e.ctx backend) (size : sels.length = count.toNat)
    (wire : s.code.unread e.program = src :: addr :: stop :: packed :: count :: sels ++ tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (chainWith backend e s ord (header.toNat % 16))
      (base e.ctx 0 (ord.map UInt8.toNat) header (src :: addr :: stop :: packed :: count :: sels) (view e s)) := by
  obtain ⟨_, l₁,r₁⟩ := BaseValue.advance good.1 wire
  obtain ⟨_, l₂,r₂⟩ := BaseValue.advance l₁ r₁
  obtain ⟨rs,l₃,r₃⟩ := BaseValue.advance l₂ r₂
  obtain ⟨rp,l₄,r₄⟩ := BaseValue.advance l₃ r₃
  simp only [base, family]
  unfold chainWith
  rw [BaseValue.operand_eq e.fetch e s e.sized ord good good.1 wire]
  cases a : (view e s).source (ord.map UInt8.toNat) src with
  | none => simp [VM.chain, a]
  | some state =>
    simp only [Option.map_some, bind, Option.bind_some]
    rw [BaseValue.operand_eq e.fetch e s e.sized ord good l₁ r₁]
    cases b : (view e s).source (ord.map UInt8.toNat) addr with
    | none => simp [VM.chain, a, b]
    | some start =>
      simp only [Option.map_some, Option.bind_some, rs, rp]
      rw [resolved e ord _ _ _ _ _ _ _ _ _ _ a b]
      cases read : (readInteger start).map UInt64.toNat with
      | none => exact .none
      | some first =>
        simp only [bind, Option.bind_some]
        let next := {s with code := (((s.code.skip 1).skip 1).skip 1).skip 1}
        have fresh : Valid e next sizeMax budget := ⟨l₄,good.2⟩
        have seg := Segments.call_eq e next ord count sels tail fresh small size r₄
        change Option.Rel _ _ (VM.segments (view e s) _ _ _) at seg
        change Option.Rel _ ((Segments.call e next ord).bind _) _
        cases lhs : Segments.call e next ord <;> rw [lhs] at seg
        all_goals
          cases rhs : VM.segments (view e s) (ord.map UInt8.toNat) count sels <;> rw [rhs] at seg
          all_goals cases seg
        case none.none.none => exact .none
        case some.some.some phys logical rel =>
          obtain ⟨parts,done⟩ := phys
          obtain ⟨vs,m⟩ := logical
          obtain ⟨rfl, suffix, _, valid, rfl⟩ := rel
          have limits := Segments.bounds e s ord count sels good rhs
          dsimp (config := {instances := true}) only [Option.bind_some, HashChain.layout]
          rw [totalLength_eq _ _ limits.1 limits.2]
          by_cases geometry : parts.length ≤ 62 ∧ parts.flatten.length+counterWidth packed+nodeSize packed ≤ 1024 ∧
              state.length = nodeSize packed ∧ first ≤ stop.toNat
          · simp only [guard, if_pos geometry, pure, Option.bind_some]
            have charge := BaseValue.pay_eq e done
              (chainCost e.abi parts.flatten.length parts.length (counterWidth packed) (nodeSize packed)
                (stop.toNat-first)) valid small
            cases pay : BaseValue.pay done _ <;> rw [pay] at charge
            all_goals
              cases debit : (view e done).debit _ <;> rw [debit] at charge
              all_goals cases charge
            case none.none.none => exact .none
            case some.some.some paid _ agree =>
              obtain ⟨_,ok,rfl⟩ := agree
              have bound := packed.toNat_lt
              have hs := geometry.2.2.1
              rw [compute_eq _ _ faithful _ _ _ _ _ (by rw [width_eq]; omega) (by rw [width_eq]; omega)
                (by rw [hs,node_eq]; omega) (by rw [hs,node_eq]; omega) geometry.2.2.2
                (Nat.le_of_lt_succ stop.toNat_lt), hs]
              cases value : chainRounds e.ctx parts.flatten (counterWidth packed) (nodeSize packed) first
                  (stop.toNat-first) state with
              | none => exact .none
              | some out => exact BaseValue.put_eq e _ _ _ _ ok valid.1 suffix
          · simp only [guard, if_neg geometry]; exact .none

theorem chain_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (header src addr stop packed count : UInt8)
    (sels : Bytes) (family : header.toNat / 16 = 14) (tail : Bytes) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32) (size : sels.length = count.toNat)
    (wire : s.code.unread e.program = src :: addr :: stop :: packed :: count :: sels ++ tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (chain e s ord (header.toNat % 16))
      (base e.ctx 0 (ord.map UInt8.toNat) header (src :: addr :: stop :: packed :: count :: sels) (view e s)) :=
  chainWith_eq none e s ord _ _ _ _ _ _ _ family tail good small (by intro h eq; contradiction) size wire

theorem chainWith_len {backend : Option ChainHost} {e : Env σ} {s next : State σ} {ord : Option UInt8} {dst : Nat}
    (done : chainWith backend e s ord dst = some next) : next.code.len = s.code.len := by
  simp only [chainWith, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨_, _, a, _, _, b, _, _, stop, _, _, packed, _, _, _, _, seg, _, _, _, _, _, _, put⟩ := done
  exact (BaseValue.put_len put).trans ((Segments.call_len seg).trans ((BaseValue.byte_len packed).trans
    ((BaseValue.byte_len stop).trans ((BaseValue.operand_len b).trans (BaseValue.operand_len a)))))

theorem chain_len {e : Env σ} {s next : State σ} {ord : Option UInt8} {dst : Nat}
    (done : chain e s ord dst = some next) : next.code.len = s.code.len := chainWith_len done

end RegScript.CSource.HashExec
