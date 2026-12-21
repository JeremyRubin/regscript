import RegScript.CSource.Frame.RepeatIR
import RegScript.CSource.Walk.Code

namespace RegScript.CSource.FrameRepeat
open RestrictedC.Verifier.Walk (enterRepeat importedEnterRepeat enter_repeat_source)

private theorem selected : Dispatch.lookup "enter_repeat" = Clang.read importedEnterRepeat := by
  apply ((Dispatch.generator_iff (Walk.generated enterRepeat ⟨5,by decide⟩ rfl) _).mpr _).symm
  rw [enter_repeat_source]
  cases Clang.Release.layout.val <;> rfl

def call (a : Input) (c : Cells) :=
  (Dispatch.lookup "enter_repeat").bind (IR.run a c)

theorem call_eq (a : Input) (c : Cells) : call a c = IR.run a c enterRepeat := by
  rw [call,selected,IR.round_trip]

private theorem stop_eq (pos : Nat) (len : UInt8) :
    (pos.toUInt64 + len.toUInt64).toUInt32 = (pos + len.toNat).toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp <;> omega

theorem scan (pos : Nat) (last : UInt8) (len : Nat) (c : Cells)
    (short : len < 256) (fits : pos + len < 2^32) :
    call ⟨pos.toUInt64,last,len.toUInt8,true⟩ c =
      some (⟨c.limit.toUInt32,(pos+len).toUInt32,c.ordinal,len.toUInt8,1⟩,
        {c with limit := (pos+len).toUInt64}) := by
  rw [call_eq, IR.scan]
  have cast : (pos+len).toUInt32.toUInt64 = (pos+len).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat_of_lt' fits, UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)]
  simp only [stop_eq, UInt8.toNat_ofNat_of_lt' short, cast]

theorem active (pos : Nat) (last len : UInt8) (c : Cells) :
    let stop := (pos+len.toNat).toUInt32
    call ⟨pos.toUInt64,last,len,false⟩ c =
      some (⟨c.limit.toUInt32,stop,c.ordinal,len,last.toUInt16 + 1⟩,⟨stop.toUInt64,0,true,some 0⟩) := by
  have widen : (last.toNat+1).toUInt16 = last.toUInt16 + 1 := UInt16.toNat_inj.mp (by simp [UInt16.toNat_add])
  rw [call_eq, IR.active]
  simp only [stop_eq,widen]

theorem visits_eq (last : UInt8) : (last.toUInt16 + 1).toNat = last.toNat + 1 := by
  simp [UInt16.toNat_add,Nat.mod_eq_of_lt (show last.toNat + 1 < 2^16 by have := last.toNat_lt; omega)]

end RegScript.CSource.FrameRepeat
