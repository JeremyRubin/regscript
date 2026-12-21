import RegScript.RV.Match.Run

/-! Run the linked match with external calls identified by their target
addresses. The host receives the actual machine registers and RAM. The
log records each page at the time of the call, before later writes. -/
namespace RegScript.RVPagedMatch
open RV64 Zstd

structure Host where
  copied : Registers → RAM → Registers
  visit : Registers → RAM → Registers × RAM

/-- The caller, memcpy and an enabled visitor have distinct entry points.
Only the visitor may update RAM outside the copy destination. -/
structure Host.Valid (host : Host) (ret visitor : Nat) (h : Prefix)
    (f out base start last : Nat) : Prop where
  caller : ret ≠ 0x12000
  observer : visitor ≠ 0 → visitor ≠ ret ∧ visitor ≠ 0x12000
  copy : ∀ args m, Restores args (host.copied args m)
  page : ∀ args m, Restores args (host.visit args m).1 ∧
    Protected h f out base start last m (host.visit args m).2

structure Delivery where
  context : Nat
  offset : Nat
  bytes : List UInt8

def snapshot (args : Registers) (m : RAM) : Delivery :=
  ⟨args 10, args 11, (List.range (args 13)).map (fun i => m (args 12+i))⟩

def pageData (ctx size : Nat) (bytes : RAM) (page : Nat) : Delivery :=
  let offset := page * 2048
  ⟨ctx, offset, (List.range (min 2048 (size-offset))).map (fun i => bytes (offset+i))⟩

/-- Each step consumes a transfer out of the image, including the final
return. All other exits, unknown targets and fuel exhaustion fail. -/
def serve (host : Host) (ret visitor : Nat) :
    Nat → Trace × RAM → Option (Registers × RAM × List Delivery)
  | fuel+1, (.tail target args, mem) =>
    if target = ret then some (args, mem, [])
    else if target = 0x12000 then
      let copied := FourHNative.copyBytes mem (args 11) (args 10) (args 12)
      serve host ret visitor fuel ((resume 105 args (host.copied args copied)).drive copied)
    else if target = visitor ∧ visitor ≠ 0 then
      let result := host.visit args mem
      (serve host ret visitor fuel ((resume 93 args result.1).drive result.2)).map
        fun (regs, ram, pages) => (regs, ram, snapshot args mem :: pages)
    else none
  | _, _ => none

def Delivers (host : Host) (ret visitor : Nat) (finish : Trace → RAM → Prop)
    (pages : List Delivery) (fuel : Nat) (run : Trace × RAM) : Prop :=
  ∃ regs ram, serve host ret visitor fuel run = some (regs, ram, pages) ∧
    finish (.tail ret regs) ram

/-- A copy consumes one external transfer and no page observations. -/
theorem Copies.deliver {host : Host} {h : Prefix} {ret visitor f out base start last : Nat}
    {before finish : Trace → RAM → Prop} {left reserve fuel : Nat}
    {tr : Trace} {m : RAM} {pages : List Delivery}
    (valid : host.Valid ret visitor h f out base start last)
    (calls : Copies base (min h.size 131072) 105 before left tr m)
    (next : ∀ t a, before t a → ∀ n, reserve ≤ n →
      Delivers host ret visitor finish pages n (t.drive a))
    (enough : left + reserve ≤ fuel) :
    Delivers host ret visitor finish pages fuel (tr.drive m) := by
  induction calls generalizing fuel with
  | done complete => exact next _ _ complete _ (by omega)
  | @call left args mem _ _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨regs, ram, ran, post⟩ := ih _ (valid.copy args _) (fuel := fuel) (by omega)
      refine ⟨regs, ram, ?_, post⟩
      change serve host ret visitor (fuel+1) (.tail 0x12000 args, mem) = _
      rw [serve, if_neg (Ne.symm valid.caller), if_pos rfl]
      exact ran

theorem drive_stable (tr : Trace) (m : RAM) :
    (tr.drive m).1.drive (tr.drive m).2 = tr.drive m := by
  induction tr generalizing m with
  | read n addr k ih => exact ih _ _
  | write n addr v t ih => exact ih _
  | _ => rfl

end RegScript.RVPagedMatch
