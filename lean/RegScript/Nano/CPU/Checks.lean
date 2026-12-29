import RegScript.Nano.CPU.Transition

namespace RegScript.NanoBase.CPU.Checks

#guard (compile (.repeatN 1000000 xorBit)).cycles == 4000000

private def output (c : Body 1) (b : Bool) :=
  ((compile c).execute ⟨0, some (fun _ => b)⟩).data.map (fun f => f 0)

-- Overwriting the condition must never enable the other arm.
#guard output (.branch 0 (.literal 0 false) .reject) true == some false
#guard output (.branch 0 (.seq (.literal 0 true) .reject) (.repeatN 0 .reject)) false == some false
#guard output (.seq (.branch 0 .skip .reject) (.literal 0 true)) false == none

#guard [true,false].all fun a => [true,false].all fun b =>
  let f : Frame 6 := fun i => if i = 0 then a else b
  ((compile xorBit).execute ⟨0,some f⟩).data.map (fun g => g 5) == some (xor a b)

end RegScript.NanoBase.CPU.Checks
