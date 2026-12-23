import RegScript.Nano.Batch.Context

namespace RegScript.NanoBase.BatchWidth
open BatchContext UlebSelect ReleaseBatch

/-- Use the validated schedule to advance a whole-program scanner. The
scratch is returned to zero so the caller can reuse it at the next
instruction or speculative interval. Sizes include the one-byte header. -/
def body (p : Ports input) (src : Layout input m) (n : Nat) (choose : (Nat → Body m) → Body m)
    (scratch : Scratch n m) (next : Nat → Body m) : Body m :=
  BatchContext.body p src n choose scratch fun a v temp =>
    .seq (temp.link (Product.constant (fun _ => false))) (next (1+(payloadStart a v+v.size)))

theorem body_eq (p : Ports input) (src : Layout input m) (bs : Bytes) (a : Nat) (banks free : Fin (2^32))
    (choose : (Nat → Body m) → Body m) (scratch : Scratch bs.length m) (next : Nat → Body m) (f : Frame m)
    (enc : Encoded p.bytes (src.get f) bs) (bankBits : ∀ i, src.get f (p.banks i)=banks.val.testBit i.val)
    (freeBits : ∀ i, src.get f (p.free i)=free.val.testBit i.val)
    (choice : ∀ g, run (choose g) f = if a≤bs.length then run (g a) f else none)
    (apart : ∀ a s ha hs i, (scratch a s ha hs).localPin (src.pin i) = none)
    (blank : ∀ a s ha hs, (scratch a s ha hs).get f = fun _ => false) :
    run (body p src bs.length choose scratch next) f =
      (ReleaseBatch.read a banks free bs).bind (fun q => run (next (1+(bs.length-q.2.length))) f) := by
  let last (q : Batch × Bytes) := run (next (1+(bs.length-q.2.length))) f
  have proof := BatchContext.body_refines p src f bs a banks free choose scratch
    (fun a v temp => .seq (temp.link (Product.constant (fun _ => false))) (next (1+(payloadStart a v+v.size))))
    some last enc bankBits freeBits choice apart
  unfold body
  have identity (x : Option (Frame m)) : x.bind some=x := by cases x <;> rfl
  apply Eq.trans (identity _).symm
  apply proof
  intro v valid ha hs
  dsimp only
  intro arLen plLen out
  have bound : payloadStart a v+v.size≤bs.length := by
    simp only [BatchFrame.plan,bind,guard,Option.bind_eq_some_iff,Prod.exists] at valid
    rcases valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ok,e⟩
    cases e
    split at ok <;> simp_all [payloadStart,idStart,arStart]
  rw [run,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some,Layout.put_put,
    ← blank a v.size ha hs,Layout.put_get]
  simp [last,spans,Nat.sub_sub_self bound]

end RegScript.NanoBase.BatchWidth
