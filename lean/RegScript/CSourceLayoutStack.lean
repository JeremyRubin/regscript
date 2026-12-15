import RegScript.CSourceLayoutFields
import RegScript.CSourceScanPass
import RegScript.CSourceLayoutOrdinal
import RegScript.NativeLayoutScopes

namespace RegScript.CSource.LayoutPass
open Step Driver Native

structure Rep (wire : Bytes) (target : UInt32) (ord : Fin 4 → Option UInt8)
    (c : Step.State μ) (s : Scan.State) (log : Native.Layout.Log UInt64) : Prop where
  reader : ScanStack.Rep c s
  offset : c.layout.offset = target
  ordinals : c.layout.ordinal = ord
  next : c.layout.next = log.counts.next
  result : c.layout.result = log.counts.selected
  stack : Stack c.slots c.layout s.frames log.repeats
  scopes : Native.Layout.Scopes wire s log

end RegScript.CSource.LayoutPass
