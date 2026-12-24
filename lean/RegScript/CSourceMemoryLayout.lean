import RegScript.CSourceFrontend
import RegScript.CSource.Bank.Read
import RegScript.CSource.Memory.Source
import RegScript.CSource.Memory.Operand
import RegScript.CSource.Memory.Write
import RegScript.CSource.Memory.Segments

/-! Checked trees for the declared (nonnull deques) memory path. The C
takes and writes of spans act on named cells or one of the projected live
bank records. All borrowed bytes in a group are captured before its write. -/
namespace RegScript.CSource.MemoryServices

set_option maxRecDepth 4096

def importedSource := cTree! "memory.c" "rs_source" []

theorem source_tree : SourceTable.read importedSource = some RestrictedC.sourceProgram := by
  have matched : ∃ size32, importedSource = RestrictedC.sourceProgram.tree size32 := by
    first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  obtain ⟨size32,h⟩ := matched
  rw [h, SourceTable.round_trip]

def sourceCode := (SourceTable.read importedSource).get (by rw [source_tree]; rfl)

theorem source_code : sourceCode = RestrictedC.sourceProgram :=
  Option.some.inj ((Option.some_get _).trans source_tree)

theorem source_valid (sel : UInt8) (inLoop : Bool) :
    (sourceCode.route (cEnumValue! "RS_REGISTERS") sel inLoop).valid := by
  apply RestrictedC.SourceProgram.route_valid
  rw [source_code]
  exact RestrictedC.source_ranges

def importedOperand := cTree! "memory.c" "rs_operand" []

theorem operand_tree : OperandRead.read importedOperand = some RestrictedC.operandProgram :=
  (OperandRead.read_iff _ _).mpr ⟨rfl,rfl⟩

def operandCode := (OperandRead.read importedOperand).get (by rw [operand_tree]; rfl)

theorem operand_code : operandCode = RestrictedC.operandProgram :=
  Option.some.inj ((Option.some_get _).trans operand_tree)

def importedRead := cTree! "memory.c" "deque_read" []
def importedSelector := cTree! "memory.c" "deque_source" []

theorem read_tree : BankRead.read importedRead = some RestrictedC.dequeReadProgram := by
  rw [show importedRead = RestrictedC.dequeReadProgram.tree by rfl, BankRead.read_round_trip]

theorem bank_selector_tree : BankRead.selector importedSelector = some RestrictedC.selectorProgram := by
  rw [show importedSelector = RestrictedC.selectorProgram.tree by rfl, BankRead.selector_round_trip]

def readCode := (BankRead.read importedRead).get (by rw [read_tree]; rfl)
def bankSelector := (BankRead.selector importedSelector).get (by rw [bank_selector_tree]; rfl)

theorem read_code : readCode = RestrictedC.dequeReadProgram :=
  Option.some.inj ((Option.some_get _).trans read_tree)

theorem selector_code : bankSelector = RestrictedC.selectorProgram :=
  Option.some.inj ((Option.some_get _).trans bank_selector_tree)

def importedWrite := cTree! "memory.c" "rs_write_value" []
def importedPush := cTree! "memory.c" "push" []

theorem write_tree :
    Destination.read importedWrite importedPush = some RestrictedC.writeProgram := by
  rw [show importedWrite = RestrictedC.writeProgram.writeTree by rfl,
    show importedPush = RestrictedC.writeProgram.pushTree by rfl, Destination.round_trip _ (by decide)]

def writeCode := (Destination.read importedWrite importedPush).get (by rw [write_tree]; rfl)

theorem write_code : writeCode = RestrictedC.writeProgram :=
  Option.some.inj ((Option.some_get _).trans write_tree)

def importedAppend := cTree! "memory.c" "append_segment" []
def importedSegmentsWrapper := cTree! "memory.c" "rs_segments" []

theorem segments_wrapper : importedSegmentsWrapper = RestrictedC.segmentsTree := rfl

def importedSegments := cTree! "memory.c" "rs_segment_list" []

theorem segments_tree :
    SegmentRead.read importedAppend importedSegments = some RestrictedC.segmentProgram := by
  have matched : ∃ size32, importedAppend = RestrictedC.segmentProgram.appendTree size32 := by
    first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  obtain ⟨size32,h⟩ := matched
  rw [h,show importedSegments = RestrictedC.segmentProgram.loopTree by rfl,SegmentRead.round_trip]

def segmentCode := (SegmentRead.read importedAppend importedSegments).get (by rw [segments_tree]; rfl)

theorem segment_code : segmentCode = RestrictedC.segmentProgram :=
  Option.some.inj ((Option.some_get _).trans segments_tree)

end RegScript.CSource.MemoryServices
