import RegScript.CSource.Frame.Operands

namespace RegScript.CSource.FrameRepeat
open FrameOperand
open RestrictedC.Verifier.Walk (importedEnterRepeat)

set_option maxRecDepth 8192

structure Plan where
  scanVisits : UInt16
  extra : UInt16
  slot : UInt8
  inLoop : Bool
  ordinal : UInt8

private def stop : Tree → Bool
  | .node "DeclStmt" [.node "VarDecl end:uint32_t" [.node "CStyleCastExpr IntegralCast:uint32_t" [
      .node "BinaryOperator +:size_t" [start,.node "ImplicitCastExpr IntegralCast:size_t" [n]]]]] =>
    load pos start && parameter "length" n
  | _ => false

private def outer : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node "MemberExpr ->ordinal:uint8_t" [m]] =>
    DirectoryLoop.machine m
  | _ => false

private def visits : Tree → Option (UInt16 × UInt16)
  | .node "ImplicitCastExpr IntegralCast:uint16_t" [.node "ConditionalOperator:int" [
      .node "ImplicitCastExpr IntegralCast:int" [scan],yes,.node "BinaryOperator +:int" [
        .node "ImplicitCastExpr IntegralCast:int" [.node "CStyleCastExpr IntegralCast:uint16_t" [last]],n]]] => do
    guard (Walk.scanArg scan && parameter "last_ordinal" last)
    return ((← Walk.bit yes).toNat.toUInt16,(← Walk.bit n).toNat.toUInt16)
  | _ => none

private def reset : Tree → Option (UInt8 × Bool × UInt8)
  | .node "IfStmt" [.node "UnaryOperator !:int" [scan],.node "CompoundStmt" [
      .node "BinaryOperator =:uint8_t" [.node "UnaryOperator *:uint8_t" [
        .node "ImplicitCastExpr LValueToRValue:uint8_t *" [.node "DeclRefExpr ParmVarDecl ordinal:uint8_t *" []]],
        .node "ImplicitCastExpr IntegralCast:uint8_t" [slot]],
      .node "BinaryOperator =:_Bool" [.node "MemberExpr ->in_loop:_Bool" [m],
        .node "ImplicitCastExpr IntegralToBoolean:_Bool" [flag]],
      .node "BinaryOperator =:uint8_t" [.node "MemberExpr ->ordinal:uint8_t" [t],
        .node "ImplicitCastExpr IntegralCast:uint8_t" [ord]]]] => do
    guard (Walk.scanArg scan && DirectoryLoop.machine m && DirectoryLoop.machine t)
    return ((← Walk.bit slot).toNat.toUInt8,← Walk.bit flag,(← Walk.bit ord).toNat.toUInt8)
  | _ => none

def decode : Tree → Option Plan
  | .node "FunctionDecl static enter_repeat:void (Machine *, Reader *, Frame *, uint8_t *, uint8_t, uint8_t, _Bool)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl r:Reader *" [],.node "ParmVarDecl f:Frame *" [],
      .node "ParmVarDecl ordinal:uint8_t *" [],.node "ParmVarDecl last_ordinal:uint8_t" [],
      .node "ParmVarDecl length:uint8_t" [],.node "ParmVarDecl scan:_Bool" [],
      .node "CompoundStmt" [bound,frame,active,limit]] => do
    guard (stop bound)
    let (resume,ordinal,length,count) ← assignment frame
    guard (word "end" resume && outer ordinal && parameter "length" length)
    let (scan,extra) ← visits count
    let (slot,flag,ord) ← reset active
    guard (word "end" (← storeLimit limit))
    return ⟨scan,extra,slot,flag,ord⟩
  | _ => none

theorem decoded : (decode importedEnterRepeat).isSome = true := by rfl
def plan := (decode importedEnterRepeat).get decoded

theorem round_trip : decode (RestrictedC.Verifier.Walk.enterRepeat.tree false) = some plan := by
  rw [← RestrictedC.Verifier.Walk.enter_repeat_source]
  exact (Option.some_get decoded).symm

theorem scan_visits : plan.scanVisits = 1 := by rfl
theorem extra_visit : plan.extra = 1 := by rfl
theorem initial : plan = ⟨1,1,0,true,0⟩ := by rfl

/-- The C expression promotes the widened byte before adding one.
Even ordinal 255 leaves a nonzero visit count after narrowing. -/
theorem visits_eq (last : UInt8) :
    (last.toUInt16 + plan.extra).toNat = last.toNat + 1 := by
  rw [extra_visit, UInt16.toNat_add]
  simp [Nat.mod_eq_of_lt (show last.toNat + 1 < 2^16 by have := last.toNat_lt; omega)]

end RegScript.CSource.FrameRepeat
