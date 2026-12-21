import RegScript.RV64
import RegScript.RVLeaves

/-! Symbolic execution of the linked read_prefix helper. The second tag
load and the reload of the advanced input pointer are explicit because
the machine branches on their responses after writing to memory. -/
namespace RegScript.RVPrefix
open RV64

variable (m : Alu)

def reject : Trace := .ret (m.addWord (m.plus 0 0) 0)

def payload (size remaining flag : Nat) :=
  if remaining = 0 then reject m else
    let check := m.mask (m.ltU size remaining) flag
    let value := m.mask (m.plus check (2^64-1)) size
    Trace.ret (m.addWord value 0)

def scheduled (ptr tape size remaining : Nat) : Trace :=
  let pages := m.shift (m.plus size 2047) 11
  let scaled := m.minus (m.left pages 3) (m.left pages 1)
  let n := m.shift (m.plus scaled (2^64-377)) 3
  if remaining < n then reject m else
  .read 8 (m.plus ptr 0) fun base =>
    let left := m.minus remaining n
    .write 8 (m.plus ptr 0) (m.plus base n) <|
    .write 8 (m.plus ptr 8) left <|
    .write 8 (m.plus tape 0) base <|
      if base = 0 then reject m else
      let pad := m.mask scaled 6
      if pad = 0 then payload m size left pad else
      let last := m.shift (m.plus scaled (2^64-384)) 3
      .read 1 (m.plus (m.plus base last) 0) fun b =>
        if m.shift b pad ≠ 0 then reject m else payload m size left (m.shift b pad)

def checked (ptr tape remaining size minimum : Nat) : Trace :=
  if size < minimum then reject m else
  if m.plus 0x3d1000 (2^64-0x700) < size then reject m else
  .write 8 (m.plus tape 0) 0 <|
    if size < m.plus 0x20000 1 then payload m size remaining (m.plus 0 1)
    else scheduled m ptr tape size remaining

def extended (after ptr tape base remaining width : Nat) : Trace :=
  if remaining < width then reject m else
  let left := m.minus remaining width
  .write 8 (m.plus ptr 0) (m.plus after width) <|
  .write 8 (m.plus ptr 8) left <|
  .read 1 (m.plus base 0) fun tag =>
  .read 1 (m.plus base 2) fun b =>
  .read 1 (m.plus base 1) fun a =>
    let mark := m.plus 0 253
    let hi := m.left b 8
    if tag ≠ mark then
      .read 1 (m.plus base 4) fun d =>
      .read 1 (m.plus base 3) fun c =>
        let upper := m.join (m.left c 16) (m.leftWord d 24)
        checked m ptr tape left (m.join upper (m.join a hi)) 65536
    else checked m ptr tape left (m.join hi a) mark

def tagged (after ptr tape base remaining tag : Nat) : Trace :=
  if tag = 0 then reject m else
  if tag ≠ m.plus 0 255 then
    if m.plus 0 252 ≥ tag then
      .write 8 (m.plus tape 0) 0 (payload m tag remaining (m.plus 0 1))
    else if tag = m.plus 0 253 then extended m after ptr tape base remaining (m.plus 0 2)
    else extended m after ptr tape base remaining (m.plus 0 4)
  else reject m

def initial (ptr : Nat) (next : Nat → Nat → Nat → Nat → Trace) : Trace :=
  .read 8 (m.plus ptr 0) fun base =>
    if base = 0 then .ret (m.addWord base 0) else
    .read 8 (m.plus ptr 8) fun len =>
      let limit := sx 32 (0xffc2f * 4096)
      if m.plus len (m.plus limit 0x700) < m.plus limit 0x701 then reject m else
      let remaining := m.plus len (2^64-1)
      .write 8 (m.plus ptr 0) (m.plus base 1) <|
      .write 8 (m.plus ptr 8) remaining <|
      .read 1 (m.plus base 0) (next base len remaining)

def effects (ptr tape : Nat) : Trace :=
  initial m ptr fun base _ remaining => tagged m (m.plus base 1) ptr tape base remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem execute (r : Registers) :
    run m (load readPrefixBytes 0) 81 0 r = effects m (r 10) (r 11) := by rfl

end RegScript.RVPrefix
