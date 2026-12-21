import RegScript.Nano.Circuit.Compile

namespace RegScript.NanoBase.Auth
open Compile

structure SigMode where
  anyone : Bool
  allOutputs : Bool
  single : Bool
deriving DecidableEq

/-- Row 0 carries the hash type. The low two bits address one of four
constant mode rows. Rows 5 and 6 return the selected mode and ANYONECANPAY.
No transaction data enters code generation. -/
private def flagsProgram : Program 7 8 :=
  let modes : Address 7 8 := ⟨[(0,1), (0,0)], #[some 1, some 2, some 3, some 4]⟩
  let rejectReserved := ([2,3,4,5,6] : List (Fin 8)).foldr
    (fun i next => Program.branch (0,i) .reject next) .skip
  let anyone : Program 7 8 := .branch (0,7)
    (.branch (0,1) (.set 6 (.literal 1))
      (.branch (0,0) (.set 6 (.literal 1)) .reject))
    (.set 6 (.literal 0))
  .seq rejectReserved (.seq anyone
    (.seq (.set 1 (.literal 1)) (.seq (.set 2 (.literal 1))
      (.seq (.set 3 (.literal 0)) (.seq (.set 4 (.literal 2)) (.load 5 modes))))))

def flagsBody : Body 56 := lower flagsProgram

private def flagFrame (t : UInt8) : Frame 56 :=
  fun j => if j.val < 8 then t.toBitVec.getLsbD j.val else false

def sigMode (t : UInt8) : Option SigMode :=
  (run flagsBody (flagFrame t)).map fun f =>
    ⟨f (wire (rows := 7) (width := 8) 6 0), f (wire (rows := 7) (width := 8) 5 0),
     f (wire (rows := 7) (width := 8) 5 1)⟩

theorem sigMode_eq (t : UInt8) : sigMode t =
    if [0,1,2,3,129,130,131].contains t.toNat then
      some ⟨decide (128 ≤ t.toNat), decide (t.toNat%4 ≤ 1), decide (t.toNat%4 = 3)⟩
    else none := by
  have all : ∀ i : Fin 256, sigMode i.val.toUInt8 =
    if [0,1,2,3,129,130,131].contains i.val then
      some ⟨decide (128 ≤ i.val), decide (i.val%4 ≤ 1), decide (i.val%4 = 3)⟩
    else none := by decide +kernel
  simpa using all t.toFin

end RegScript.NanoBase.Auth
