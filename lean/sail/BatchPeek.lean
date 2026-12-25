import BatchPeekLength

/-! A successful cursor resolution covers both checks in rs_deque_peek.
    The two output words are local to the argument visitor. Processing
    rejoins the literal path before comparing the fuel balance. -/
namespace RegScript.RV64.SailProof.Batch.Peek

open BatchId CSource.Charge

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {l : Site}
  {text : List Nat} {pc helper fuel d id age lengths arena first index ptr p n reader take writePC : Nat}
  {shape : ReleaseDirectory.Bank} {banks : List ReleaseMachine.Bank} {bank : ReleaseMachine.Bank}
  {xs : Bytes} {work : Work} {calls : UInt32}

def output (v : Registers) (m : RAM) (p n : Nat) :=
  storeLE (storeLE m 8 (base v+48) p) 8 (base v+56) n

theorem output.keep {i : Nat} (away : i < base v+48 ∨ base v+64 ≤ i) :
    output v m p n i = m i :=
  (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))

theorem output.span (stack : Mapped domain 176 (base v)) (room : p < 2^64) (small : n ≤ 520) :
    ValueSpan domain v (output v m p n) p n := by
  refine ⟨stack, ?_, read_store _ _ _ _ (by change n < 2^64; omega), small⟩
  exact (read_same _ _ fun i lo hi => store_outside _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ room)

theorem Code.pay (code : Code (loadLinked text 0) l helper)
    (arg : ArgumentCode text l reader take) (payment : Payment (loadLinked text 0) l writePC)
    (found : Found text domain s v pc l helper m d index ptr p n)
    (stack : Mapped domain 176 (base v)) (room : p < 2^64) (bound : n ≤ 520)
    (meter : Receipt domain v m work calls) (small : index < 2^64) :
    PaymentResult text domain s l writePC v pc d index ptr p n (output v m p n) work := by
  obtain ⟨f, t, live, src, size, hit⟩ := found
  have top := live.frame.top
  rw [live.sp] at top
  have := live.frame.room
  have image := arg.uleb.toImage
  have back : Link.AtPC text domain s (f+4) (l.start+68) (put t 10 1) (output v m p n) := by
    apply hit.then_segment image (by decide)
    rw [code.span, live.out, src, size, live.link,
      show rv.plus (base v+48) 0 = base v+48 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v+48) 8 = base v+56 from Nat.mod_eq_of_lt (by omega),
      target_aligned code.room (by unfold address origin; omega), dispatch_zero]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
  have test := code.resume (put t 10 1)
  rw [if_pos (by change (1 : Nat) ≠ 0; decide)] at test
  have resumed := back.then_tail image (by decide) test
  have held := (live.temp 10 1 (by decide)).toActive.store
    (a := output v m p n) (fun i area => output.keep (by omega))
  have paid := payment.run image arg.ids arg.pop resumed held (output.span stack room bound)
    (meter.keep fun i away _ => output.keep (by omega))
    (by change t 22 < 2^64; rw [live.dest]; exact small)
  change PaymentResult _ _ _ _ _ _ _ _ (t 22) (t 26) _ _ _ _ at paid
  rw [live.dest, live.descriptor] at paid
  exact paid

theorem Code.run (code : Code (loadLinked text 0) l helper)
    (arg : ArgumentCode text l reader take) (payment : Payment (loadLinked text 0) l writePC)
    (hit : Link.AtPC text domain s fuel (l.start+62) w m)
    (active : Active domain v pc d w m) (stack : Mapped domain 176 (base v))
    (slot : Field domain v 8 (v 10+352)) (selected : readLE m 4 (base v+44) = id)
    (distance : readLE m 8 (base v+32) = age)
    (memory : SourceOp.Banks domain m (put v 12 (base v+48)) d lengths arena banks)
    (data : SourceOp.Cells domain m (v 10) (base v+48) (d+24 * id) arena lengths bank shape first)
    (valid : id < banks.length) (live : age < bank.values.length)
    (item : bank.values[bank.values.length-1-age]? = some xs)
    (bound : xs.length ≤ 520) (meter : Receipt domain v m work calls) (small : w 22 < 2^64) :
    let p := SourceOp.payloadPtr shape lengths
      (SourceOp.slotPtr arena shape (Deque.index first (bank.values.length-1-age) shape.capacity))
    let a := output v m p xs.length
    SourceOp.Borrow domain a p xs ∧ SourceOp.MeterClear (v 10) p xs.length ∧
      PaymentResult text domain s l writePC v pc d (w 22) (w 26) p xs.length a work := by
  have image := arg.uleb.toImage
  obtain ⟨_, held, pool, bankId, ageEq, atCall⟩ :=
    code.enter image hit active stack slot memory.pointer selected distance (Nat.lt_of_lt_of_le valid memory.bound)
  obtain ⟨_, held, baseEq, bankAt, dist, size, atFields⟩ :=
    code.liveCount image atCall held pool bankId ageEq memory valid data.data live
  obtain ⟨_, addr, atRow⟩ :=
    code.offsetsAt image atFields held baseEq bankAt dist size memory data.data.countBound live
  have stored := data.values _ _ item
  have found := code.find image atRow addr data.data (by omega) stored
  obtain ⟨value, away, clear⟩ := stored.span
  exact ⟨value.keep (fun i lo hi => output.keep (by omega)), clear,
    code.pay arg payment found stack (by have := value.room; omega) bound meter small⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch.Peek
