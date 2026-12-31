import ExecStreamFields

/-! Only pending state bytes feed this call's compression count. The
  descriptor charge is per expanded element, including empty elements. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

open Extensions.StreamingSha

def streamBlocks (f : Fields) (raw : Bytes) (parts : List Bytes) :=
  blocks f.mode ((raw.length-40) + (if f.framed then 8*parts.length else 0) +
    parts.flatten.length)

def streamCost (f : Fields) (raw : Bytes) (parts : List Bytes) :=
  VM.units parts.length + streamBlocks f raw parts

def streamFinal (f : Fields) : Bool :=
  match f.mode with
  | .finalize => true
  | .update => false

def streamOutput (f : Fields) (out : Bytes) :=
  if streamFinal f then out.take f.width else out

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
