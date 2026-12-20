import Std

namespace RegScript.CSource.Counted

/-- Even with no iterations left, the loop must exit through its test. -/
def loop (test step : UInt64 → UInt64 → Option UInt64) (inc : UInt64 → Option UInt64)
    (index word : UInt64) (fuel : Nat) : Option UInt64 := do
  if (← test index word) = 0 then return word
  match fuel with
  | 0 => none
  | n+1 =>
    let next ← step index word
    loop test step inc (← inc index) next n

end RegScript.CSource.Counted
