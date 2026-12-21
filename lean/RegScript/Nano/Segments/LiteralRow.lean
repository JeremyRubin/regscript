import RegScript.Nano.Operand.Source
import RegScript.Nano.Encoding.UlebSelect

namespace RegScript.NanoBase.LiteralRow
open OperandFrame

def pins (wire : UlebSelect.BytePins n) (off count : Nat) (j : Fin Width) : Source n :=
  if j.val=0 then .literal true else if j.val≤10 then .literal (count.testBit (j.val-1))
  else if (j.val-11)/8<count then .pin (wire (off+(j.val-11)/8) ⟨(j.val-11)%8,by omega⟩) else .literal false

theorem pins_eq (wire : UlebSelect.BytePins n) (f : Frame n) (bytes : List UInt8)
    (enc : UlebSelect.Encoded wire f bytes) (off count : Nat)
    (fits : count≤520) (room : off+count≤bytes.length) :
    (fun i => (pins wire off count i).read f) = BankProgram.encodeValue 520 ((bytes.drop off).take count) := by
  have length : ((bytes.drop off).take count).length=count := by simp; omega
  funext j
  by_cases live : j.val=0
  · simp [pins,BankProgram.encodeValue,live,length,fits,Source.read]
  by_cases header : j.val≤10
  · simp [pins,BankProgram.encodeValue,live,header,length,Source.read]
  by_cases inBody : (j.val-11)/8<count
  · have atByte : off+(j.val-11)/8<bytes.length := by omega
    simp only [pins,live,header,if_false,inBody,if_true,Source.read,BankProgram.encodeValue,
      List.getElem?_take_of_lt inBody,List.getElem?_drop,List.getElem?_eq_getElem atByte,Option.getD_some]
    exact enc _ atByte _
  · simp [pins,BankProgram.encodeValue,live,header,inBody,Source.read,
      List.getElem?_take_eq_none (Nat.le_of_not_gt inBody)]

end RegScript.NanoBase.LiteralRow
