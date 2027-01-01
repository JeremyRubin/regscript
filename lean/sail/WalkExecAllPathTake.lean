import WalkExecAllPathBorrow

/-! PATH and CHAIN use rs_take to write a span and advance the stream. The
  sibling read may succeed with zero bytes, including at a null input. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel start pc p q sib : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {pre node siblings rest xs ys : Bytes}
  {b preSel indexSel mode packed sel : UInt8} {index width size depth leaf : Nat}

variable {slot n ret : Nat}

def PathRead (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (v : Registers) (m : RAM) (work : Work) (calls : UInt32)
    (index width size : Nat) (mode : UInt8) (slot ret : Nat) : Option (Bytes × State) → Prop
  | none => e.result none s
  | some (xs, after) =>
    ∃ t a p cursor fuel,
      WriteState e lengths storage k pos rest after a work calls cursor ∧
      PathSlotWrites e v slot a m ∧ PathArgs e.domain v t (e.start+265) a index width size mode ∧
      (slot = 104 → t 20 = mode.toNat%128) ∧
      readLE a 8 (HashOp.base v+slot) = p ∧
      readLE a 8 (HashOp.base v+slot+8) = xs.length ∧ PathBytes e a p xs ∧
      Link.AtPC e.text e.domain s fuel ret t a

def pathStream (n : Nat) (st : State) : Option (Bytes × State) :=
  (Wire.span n st.stream).map fun (xs, tail) => (xs, {st with stream := tail})

def HashTake (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (v u : Registers) (m : RAM) (work : Work) (calls : UInt32)
    (slot ret : Nat) : Option (Bytes × State) → Prop
  | none => e.result none s
  | some (xs, after) =>
    ∃ t a p cursor fuel,
      WriteState e lengths storage k pos rest after a work calls cursor ∧
      PathSlotWrites e v slot a m ∧ Preserved u t ∧
      readLE a 8 (HashOp.base v+slot) = p ∧
      readLE a 8 (HashOp.base v+slot+8) = xs.length ∧ PathBytes e a p xs ∧
      Link.AtPC e.text e.domain s fuel ret t a

theorem BaseHandler.hashTake
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (check : ReadCheck (loadLinked e.text 0) ret (start+338))
    (caller : SliceCaller e v (e.start+265) b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (args : HashOp.Frame e.domain v u (e.start+265) m)
    (link : u 1 = address ret) (rd : u 10 = v 10+40)
    (amount : u 11 = n) (dest : u 12 = HashOp.base v+slot)
    (positive : 0 < slot) (inside : slot+16 ≤ 1224)
    (hit : Link.AtPC e.text e.domain s fuel take u m) :
    HashTake e s lengths storage k pos rest v u m work calls slot (ret+1)
      (pathStream n st) := by
  let p := readLE e.initial 8 (e.v 10+40)
  have image := handler.move.image
  obtain ⟨ptr, total, _, payload, _⟩ := ready.streamView
  have entry := handler.ctrl.entry
  have := entry.high
  have := entry.top
  have := entry.machine
  have := entry.room
  have := abi.sp
  have := abi.machine
  have := args.stack.top
  have := args.stack.fits 2
  have sizeRead := ready.stream.size.trans total
  have fits : cursor+st.stream.length < 2^64 := sizeRead ▸ read_fits m 8 _
  obtain ⟨_, steps, atCall, ram⟩ := hit
  obtain ⟨t, held, status, back, more, result⟩ :=
    verifier_take handler.control.takeLeaf atCall ram link (by omega) (by omega) fits (by omega)
      (fun i lo hi => entry.mapped i (by omega) (by omega)) (data := p)
      (by rw [rd, abi.machine]; exact ptr)
      (by rw [rd, abi.machine]; exact sizeRead)
      (by rw [rd, abi.machine]; exact ready.stream.position)
  rw [amount] at status
  rw [rd, abi.machine, dest, amount] at result
  let a := Take.after m (e.v 10+40) (HashOp.base v+slot) p cursor n st.stream.length
  have next : Link.AtPC e.text e.domain s (fuel+18) ret t a :=
    ⟨_, steps.append more, result⟩
  unfold pathStream Wire.span
  dsimp only
  rw [List.length_take]
  by_cases ok : n ≤ st.stream.length
  · rw [if_pos ok] at status
    rw [if_pos (Nat.min_eq_left ok)]
    have same : PathSlotWrites e v slot a m :=
      fun i away clear => Take.outside _ _ _ _ _ _ _ _ clear (.inr away)
    have current := ready.consume (z := a) handler.ctrl.entry handler.space handler.arena
      handler.origin ok (fun i outside => same i (by omega))
      (Take.cursor m (e.v 10+40) _ p fits ok)
    obtain ⟨address, len⟩ := Take.span m p fits ok
      (show HashOp.base v+slot ≠ 0 by omega)
      (show HashOp.base v+slot+16 ≤ e.v 10+40 ∨ e.v 10+40+24 ≤ HashOp.base v+slot by omega)
    have borrowed : RVReader.borrowed p cursor = p+cursor := by
      unfold RVReader.borrowed
      split
      · rename_i null
        have zero : e.length = 0 := Classical.byContradiction fun live =>
          ready.remaining.nonnull live null
        omega
      have room : p+cursor+st.stream.length < 2^64 := payload.room
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨t, a, p+cursor, cursor+n, _, current, same,
      held, address.trans borrowed, ?_,
      same.bytes abi inside (ready.pathBytes n), check.pass image next status⟩
    rw [List.length_take, Nat.min_eq_left ok]
    exact len
  rw [if_neg ok] at status
  rw [if_neg (show min n st.stream.length ≠ n by omega)]
  unfold a Take.after at next
  rw [if_neg ok] at next
  have reject := check.test t
  rw [if_pos status] at reject
  exact handler.hashReject caller ready.kept
    ((args.keep held (fun _ _ _ => rfl)).answer layout image
      (next.then_tail image (by decide) reject) status)

theorem BaseHandler.pathTake
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (check : ReadCheck (loadLinked e.text 0) ret (start+338))
    (caller : SliceCaller e v (e.start+265) b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (args : PathArgs e.domain v u (e.start+265) m index width size mode)
    (link : u 1 = address ret) (rd : u 10 = v 10+40)
    (amount : u 11 = n) (dest : u 12 = HashOp.base v+slot)
    (positive : 0 < slot) (inside : slot+16 ≤ 1224) (levels : slot = 104 → u 20 = mode.toNat%128)
    (hit : Link.AtPC e.text e.domain s fuel take u m) :
    PathRead e s lengths storage k pos rest v m work calls index width size mode slot (ret+1)
      (pathStream n st) := by
  have read := handler.hashTake layout check caller abi ready args.toFrame link rd amount dest
    positive inside hit
  cases result : pathStream n st with
  | none => rw [result] at read; exact read
  | some pair =>
    obtain ⟨xs, after⟩ := pair
    rw [result] at read
    obtain ⟨t, a, p, cursor, fuel, current, same, held, address, len, bytes, done⟩ := read
    have := abi.sp
    have := handler.ctrl.entry.top
    have := handler.ctrl.entry.high
    have := handler.ctrl.entry.machine
    exact ⟨t, a, p, cursor, fuel, current, same,
      args.keep held (fun i lo hi => same i (by omega) (by omega)),
      fun eq => (held 20 rfl).trans (levels eq), address, len, bytes, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
