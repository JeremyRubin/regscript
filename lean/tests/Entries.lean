import RegScript.CSource.Fault.Release

/-! Exercise both public names with null arguments. Standalone reaches
verify_input. Pooled rejects at its own remaining-ticks guard. Supply
only the LP64 parameter slots and conversions these paths require. -/
namespace RegScript.CSource.Fault.Example

private def slots : State (List (String × Address)) :=
  ⟨{ live := fun _ => true
     capacity := fun _ => 24
     base := fun i => 32 * (i+1)
     byte := fun _ => 0
     initialized := fun _ => false
     writable := fun _ => true }, []⟩

private def zero : Bytes := List.replicate 8 0

private def abi : ABI where
  layout t := if t == "size_t" || t.endsWith "*" then some ⟨8,8⟩ else none
  encode
    | "size_t", .num 0 => some zero
    | _, .ptr none => some zero
    | _,_ => none
  decode t bs := do
    guard (bs == zero)
    return if t == "size_t" then .num 0 else .ptr none
  member := fun _ _ _ => none
  fieldOffset := fun _ _ => none
  pointee := fun _ => none
  enum := fun _ => none
  maxAlign := 16

private def rt : Runtime (List (String × Address)) where
  abi := abi
  lookup := fun env _ n => env.lookup n
  reserve b s := do
    let a : Address := ⟨⟨s.env.length,0⟩,0,if b.ty == "RsResult" then 20 else 8,0⟩
    return (a,{s with env := (b.name,a) :: s.env})
  frame := fun _ => some
  enter := some
  leave := some
  constant := fun _ _ _ => none
  temporary := fun _ _ => none
  allocate := fun _ _ => none
  callback := fun _ _ _ => none

private def verdict (pooled : Bool) (depth : Nat) : Option Bool := do
  let p := Value.ptr none
  let name := if pooled then "rs_verify_pooled" else "rs_verify"
  let args := if pooled then [p,p,p,.num 0,.num 0,p,p] else [p,p,p,.num 0,p]
  let (result,_) ← Release.run rt false 5 depth name args slots
  result.truth

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

example : verdict true 1 = some false := by decide +kernel
example : verdict false 2 = some false := by decide +kernel
example : verdict false 1 = none := by decide +kernel

end RegScript.CSource.Fault.Example
