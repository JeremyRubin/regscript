import RegScript.SLHSafetyDemo
import RegScript.Conformance
import RegScript.PolicyTests
import RegScript.WireTests
import RegScript.SafetyDemo
import RegScript.SignedSafetyDemo
import RegScript.CDebit
import RegScript.COrdinals
import RegScript.CReadStack
import RegScript.COperand
import RegScript.CWrite
import RegScript.CValueEqual
import RegScript.CValueOps
import RegScript.CValueSlice
import RegScript.CValueJoinBits
import RegScript.CValueJoin
import RegScript.CValueSegments
import RegScript.CCrypto
import RegScript.CCurveOps
import RegScript.CHashRounds
import RegScript.CPolicyReserved
import RegScript.CPolicyBytes
import RegScript.CPolicyScalar
import RegScript.CPolicyCompact
import RegScript.CPolicyWords
import RegScript.CTimelock
import RegScript.CControl
import RegScript.CSigSite
import RegScript.CScanBase
import RegScript.CPolicyFrame
import RegScript.CShortWire
import RegScript.CSpan
import RegScript.ResidentReceipt
import RegScript.CSourceExecutionProof
import RegScript.CSourceProgramReceiptDemo
import RegScript.CSourceLZ4Pull

/-- info: 'RegScript.Native.Resident.checkInput_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegScript.Native.Resident.checkInput_eq

/-- info: 'RegScript.CSource.MixedReceipt.verifier_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegScript.CSource.MixedReceipt.verifier_eq

/-- info: 'RegScript.CSource.ExecutionProof.verifier_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegScript.CSource.ExecutionProof.verifier_eq

/-- info: 'RegScript.CSource.ProgramReceipt.verifier_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegScript.CSource.ProgramReceipt.verifier_eq

/-- info: 'RegScript.CSource.ProgramReceipt.callsWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegScript.CSource.ProgramReceipt.callsWalk

/-- info: 'RegScript.CSource.LZ4.decode_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegScript.CSource.LZ4.decode_refines

/-- info: 'RegScript.CSource.LZ4.decode_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegScript.CSource.LZ4.decode_plan
