"""Run the release images or a fresh extension build with Unicorn 2.1.4."""

import re
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
from struct import pack, unpack

from unicorn import (Uc, UC_ARCH_RISCV, UC_MODE_RISCV64, UC_HOOK_CODE,
                      UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE, UC_MEM_READ,
                      UC_MEM_WRITE, UC_PROT_EXEC, UC_PROT_READ)
from unicorn.riscv_const import (UC_RISCV_REG_A0, UC_RISCV_REG_PC,
                                 UC_RISCV_REG_RA, UC_RISCV_REG_SP, UC_RISCV_REG_X0)

CODE, RETURN, RECORD, DATA, OUT = 0x10000, 0x11800, 0x20000, 0x21000, 0x22000
VISITOR = RETURN + 4
MEMCPY, MEMSET = 0x12000, 0x12004
STACK = OUT + 0x1000
PRESERVED = [UC_RISCV_REG_X0 + i for i in (1, 2, 3, 4, 8, 9, *range(18, 28))]


def image(name):
    root = Path(__file__).with_name("RegScript")
    files = ("RVImage.lean", "RVLeaves.lean", "RVLinkedImages.lean", "RV/Load/Image.lean",
             "RV/Reserve/Image.lean")
    text = "".join((root / file).read_text() for file in files)
    body = text.split(f"def {name}Bytes : List Nat := [")[1].split("]")[0]
    return bytes(int(x, 16) for x in body.split(","))


def execute(name, limit, cases, rng, frame=0, spills=(1, 8)):
    vm = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    vm.mem_map(CODE, 0x2000)
    vm.mem_map(RECORD, 0x3000)
    vm.mem_write(CODE, image(name))
    vm.mem_protect(CODE, 0x2000, UC_PROT_READ | UC_PROT_EXEC)
    events = []
    steps = []

    def memory(cpu, kind, addr, size, value, _):
        if kind == UC_MEM_READ:
            value = int.from_bytes(cpu.mem_read(addr, size), "little")
        # Unicorn passes writes as signed int64, including full-width stores.
        events.append((kind, addr, size, value % (1 << (8 * size))))

    vm.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, memory)
    vm.hook_add(UC_HOOK_CODE, lambda cpu, pc, size, arg: steps.append(pc))
    stack = []
    if frame:
        vm.hook_add(UC_HOOK_CODE, lambda cpu, pc, size, arg: stack.append(cpu.reg_read(UC_RISCV_REG_SP)))
    longest = 0
    for count, (args, result, expected) in enumerate(cases(vm, rng), 1):
        for i in range(1, 32):
            vm.reg_write(UC_RISCV_REG_X0 + i, rng.getrandbits(64))
        vm.reg_write(UC_RISCV_REG_RA, RETURN)
        if frame:
            vm.reg_write(UC_RISCV_REG_SP, STACK)
            stack.clear()
            saved = [(STACK-8*(i+1), vm.reg_read(UC_RISCV_REG_X0+j))
                     for i, j in enumerate(spills)]
            expected = ([(UC_MEM_WRITE, p, 8, x) for p, x in saved] + expected +
                        [(UC_MEM_READ, p, 8, x) for p, x in saved])
        for i, arg in enumerate(args):
            vm.reg_write(UC_RISCV_REG_A0 + i, arg)
        before = [vm.reg_read(reg) for reg in PRESERVED]
        events.clear()
        steps.clear()
        # A tail call stops on arrival at the visitor, before its first instruction.
        stop = VISITOR if isinstance(result, tuple) else RETURN
        vm.emu_start(CODE, stop, count=limit+1)
        assert vm.reg_read(UC_RISCV_REG_PC) == stop, (name, count)
        assert [vm.reg_read(reg) for reg in PRESERVED] == before, (name, count)
        outputs = result if isinstance(result, tuple) else (result,)
        actual = tuple(vm.reg_read(UC_RISCV_REG_A0+i) for i in range(len(outputs)))
        assert actual == outputs, (name, count, actual, outputs)
        assert events == expected, (name, count, events, expected)
        if frame:
            # The prologue allocates once and restores sp just before returning.
            assert stack == [STACK] + [STACK-frame]*(len(steps)-2) + [STACK], (name, count, stack)
        longest = max(longest, len(steps))
    assert longest == limit, (name, longest)
    print(f"{name} matched {count} cases with a longest path of {longest} instructions.")


def slots(vm, rng):
    pages = (4_000_000 + 2047) // 2048
    size = ((pages - 64) * 6 + 7) // 8
    vm.mem_write(RECORD+16, pack("<Q", DATA))
    for tape in (rng.randbytes(size), bytes(size), b"\xff" * size):
        vm.mem_write(DATA, tape)
        bits = int.from_bytes(tape, "little")
        for i in range(64):
            yield (RECORD, i), i, []
        for i in range(64, pages):
            bit = (i-64)*6
            reads = [(UC_MEM_READ, RECORD+16, 8, DATA)]
            for j in range(bit//8, (bit+5)//8+1):
                reads.append((UC_MEM_READ, DATA+j, 1, tape[j]))
            yield (RECORD, i), (bits >> bit) & 63, reads


def destination(vm, rng):
    vm.mem_write(RECORD, pack("<Q", OUT))
    for (_, page), slot, reads in slots(vm, rng):
        pos = page * 2048
        current = OUT + slot * 2048
        vm.mem_write(RECORD+8, pack("<I", pos))
        events = [(UC_MEM_READ, RECORD+8, 4, pos), *reads,
                  (UC_MEM_READ, RECORD, 8, OUT),
                  (UC_MEM_WRITE, RECORD+24+2*slot, 2, page),
                  (UC_MEM_WRITE, RECORD+152, 8, current)]
        yield (RECORD,), current, events
        # The next fragment reuses the pointer installed at the boundary.
        if page in (0, 63, 64, 65, 66, 67, 1953):
            for offset in (1, min(2047, 3_999_999-pos)):
                vm.mem_write(RECORD+8, pack("<I", pos+offset))
                yield (RECORD,), current+offset, [(UC_MEM_READ, RECORD+8, 4, pos+offset),
                                                  (UC_MEM_READ, RECORD+152, 8, current)]


def stale_match(vm, rng):
    vm.mem_write(RECORD, pack("<QI", OUT, 7))
    yield (RECORD, 0, 1), 0, []
    yield (RECORD, 16385, 1), 0, []
    yield (RECORD, 8, 1), 0, [(UC_MEM_READ, RECORD+8, 4, 7)]
    yield (RECORD, 7, 0), 1, [(UC_MEM_READ, RECORD+8, 4, 7)]
    previous = []
    for (_, page), slot, reads in slots(vm, rng):
        if page == 0:
            previous.clear()
        previous.append((slot, reads))
        if page < 64 or (page > 76 and page != 1953 and page % 101):
            continue
        # Select an earlier page evicted by this very installation.
        for gap in range(1, 9):
            src, src_reads = previous[page-gap]
            if src != slot:
                continue
            pos = page * 2048
            current = OUT + slot * 2048
            owner = RECORD + 24 + 2*slot
            vm.mem_write(owner, pack("<H", page-gap))
            vm.mem_write(RECORD+8, pack("<I", pos))
            entry = (UC_MEM_READ, RECORD+8, 4, pos)
            events = [entry, entry, *reads, (UC_MEM_READ, RECORD, 8, OUT),
                      (UC_MEM_WRITE, owner, 2, page),
                      (UC_MEM_WRITE, RECORD+152, 8, current),
                      *src_reads, (UC_MEM_READ, owner, 2, page)]
            yield (RECORD, gap*2048, 1), 0, events
            # Interior positions reuse the installed destination.
            vm.mem_write(RECORD+8, pack("<I", pos+1))
            entry = (UC_MEM_READ, RECORD+8, 4, pos+1)
            yield (RECORD, gap*2048, 1), 0, [
                entry, entry, (UC_MEM_READ, RECORD+152, 8, current),
                *src_reads, (UC_MEM_READ, owner, 2, page)]


def linked_machine(name, rng, hosts, call):
    """Resume linked code after each host call with caller-saved registers clobbered."""
    vm = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    vm.mem_map(CODE, 0x3000)
    vm.mem_write(CODE, image(name))
    for host in hosts:
        vm.mem_write(host, pack("<I", 0x00008067))  # ret
    vm.mem_protect(CODE, 0x3000, UC_PROT_READ | UC_PROT_EXEC)
    vm.mem_map(RECORD, 0x3000)
    steps = 0
    link = None

    def step(cpu, pc, size, _):
        nonlocal link, steps
        if link is not None:
            assert pc == link
            link = None
            # Clobber ra as well, once the host ret has consumed it.
            for i in (1, 5, 6, 7, *range(10, 18), *range(28, 32)):
                cpu.reg_write(UC_RISCV_REG_X0+i, rng.getrandbits(64))
        if pc in hosts:
            link = cpu.reg_read(UC_RISCV_REG_RA)
            call(cpu, pc, link, steps)
        else:
            steps += 1

    vm.hook_add(UC_HOOK_CODE, step)

    def run(args, result):
        nonlocal steps
        for reg in PRESERVED:
            vm.reg_write(reg, rng.getrandbits(64))
        vm.reg_write(UC_RISCV_REG_RA, RETURN)
        vm.reg_write(UC_RISCV_REG_SP, STACK)
        for i, value in enumerate(args):
            vm.reg_write(UC_RISCV_REG_A0+i, value)
        before = [vm.reg_read(reg) for reg in PRESERVED]
        steps = 0
        vm.emu_start(CODE, RETURN, count=2000)
        assert vm.reg_read(UC_RISCV_REG_PC) == RETURN
        assert vm.reg_read(UC_RISCV_REG_A0) == result
        assert [vm.reg_read(reg) for reg in PRESERVED] == before
        assert link is None

    return vm, run


def check_reservation():
    vm, run = linked_machine("reserve", Random(185), (), None)
    limit = 4_000_000
    # A bad pointer combination must reject before reading any arguments.
    for args in ((0, 1, 1, OUT), (1, 1, 1, 0), (1, 0, 1, OUT)):
        run(args, 0)

    def reserve(items, expected, balance=limit):
        records = bytearray()
        for i, (physical, program) in enumerate(items):
            span = DATA + 64*i
            records += pack("<QQ", physical, 0 if program is None else span)
            if program is not None:
                if program is False:  # Non-null span with a null data pointer.
                    vm.mem_write(span, pack("<QQ", 0, 1))
                else:
                    vm.mem_write(span, pack("<QQ", span+16, len(program)) + program)
        if records:
            vm.mem_write(RECORD, bytes(records))
        before = pack("<II", balance, 0xDEADBEEF)
        vm.mem_write(OUT, before)
        run((OUT, RECORD if records else 0, len(items), OUT+4), int(expected is not None))
        after = before if expected is None else pack("<II", balance-expected, 4*expected)
        assert vm.mem_read(OUT, 8) == after
        assert not records or vm.mem_read(RECORD, len(records)) == records

    reserve([], 0)
    reserve([], None, limit+1)
    reserve([], None, 0xFFFFFFFF)
    reserve([(limit, None)]*3, 0)
    reserve([(limit+1, None)], None)
    reserve([(1, False)], None)
    reserve([(1, b"\0"*17)], None)
    reserve([(1, b"\0"*16)], 165)
    reserve([(9, b"\x80\x00\x01")], 0, 0)
    reserve([(3, b"\x09"), (7, None), (4, b"\xc0\x80\x01\x08")], 466)
    reserve([(8, None), (7, b"\x80\x01\x00")], None, 172)
    reserve([(8, None), (7, b"\x80\x01\x00")], 173, 173)
    reserve([(10, b"\x80\x80\x92\xf4\x01\x01")], limit)
    # Reservation ends at the header, even when no program bytes follow.
    # Extended counts must have no equivalent packed representation.
    for flag, declaration, cost in ((0, b"", 174), (128, b"\x80\x01", 128)):
        for code in range(128):
            prefix = bytes([flag | code]) + declaration
            reserve([(10, prefix)], cost if code < 63 else None)
            if code >= 63:
                banks = code - 63
                for routines in (0, 6, 7, 8, 255):
                    packed = banks < 8 and routines < 8 and (banks, routines) != (7, 7)
                    reserve([(10, prefix + bytes([routines]))], None if packed else cost)
    for malformed in (b"", b"\x41\x01", b"\xc1\x00\x01", b"\x80",
                      b"\x80\x80", b"\x80\x81\x00\x01", b"\x80\x81\x92\xf4\x01\x01",
                      b"\x80\xff\xff\xff\xff\x0f\x01", b"\x80\x80\x80\x80\x80\x10\x01"):
        reserve([(10, malformed)], None)
    print("Checked linked transaction reservation and both header readers.")


def match_machine(rng, visit=None):
    base = 0x30000
    calls = []

    def call(cpu, pc, link, steps):
        if pc == VISITOR:
            assert link == CODE+4*38
            assert visit is not None
            visit(cpu)
            return
        dst, src, n = (cpu.reg_read(UC_RISCV_REG_A0+i) for i in range(3))
        assert base <= dst < dst+n <= base+131072
        assert base <= src < src+n <= base+131072
        assert dst+n <= src or src+n <= dst
        calls.append((dst, src, n, link, steps))
        cpu.mem_write(dst, bytes(cpu.mem_read(src, n)))

    vm, invoke = linked_machine("emitPagedMatch", rng, (MEMCPY, VISITOR), call)
    vm.mem_map(base, 131072)

    def run(distance, length, result=1):
        calls.clear()
        invoke((RECORD, distance, length), result)
        return calls

    return vm, base, run


def check_live_match():
    """Check live transfers and resume with the memory effect of memcpy."""
    rng = Random(120)
    visits = []

    def visit(cpu):
        visits.append(tuple(cpu.reg_read(UC_RISCV_REG_A0+i) for i in range(4)))
        assert cpu.mem_read(RECORD+8, 4) == pack("<I", pos+length)
        assert cpu.mem_read(base, offset+length) == current+expected_bytes

    vm, base, run = match_machine(rng, visit)
    # Pages 64, 65 and 66 use slots 2, 1 and 0. Both lookups at the
    # boundary between 65 and 66 require two schedule bytes.
    vm.mem_write(DATA, bytes([2 | (1 << 6), 0, 0]))
    longest = 0
    # Exercise each fixed width, the seed path, clipping to two bytes,
    # and an overlapping source in the same physical page.
    cases = [(0, 2048, n) for n in (1, 2, 4, 8, 16, 32, 64, 65)]
    cases += [(0, 2048, n) for n in (3, 7, 15, 31, 63)]
    cases += [(0, 2, 2048), (13, 1, 2035), (0, 1, 2048)]
    for visitor, last, (offset, distance, length) in product((0, VISITOR), (0, RECORD+512), cases):
        pos = 66*2048 + offset
        # Also exercise the size check at a partial final page.
        end = pos+length if length % 2 else 67*2048
        ctx = rng.getrandbits(64)
        vm.mem_write(RECORD, pack("<QIIQ", base, pos, end, DATA))
        vm.mem_write(RECORD+24, pack("<HHH", 66 if offset else 0, 65, 64))
        vm.mem_write(RECORD+152, pack("<QQQQ", base if offset else 0, visitor, ctx, last))
        vm.mem_write(RECORD+512, b"\xff" * 134)
        history = rng.randbytes(131072)
        previous = history[2048:4096]
        current = history[:offset]
        period = (previous+current)[-distance:]
        expected_bytes = (period * ((length+distance-1)//distance))[:length]
        vm.mem_write(base, history)
        visits.clear()
        calls = run(distance, length)
        dst, src, width, first_link, count = calls[0]
        assert dst == base+offset
        assert src == base + (2048 if offset < distance else 0) + (pos-distance)%2048
        n = min(length, 2048-offset, 2048-(pos-distance)%2048)
        if 2 <= n <= min(distance, 64):
            expected = min(32, 1 << (n.bit_length()-1))
            resume = {2: 189, 4: 181, 8: 171, 16: 161, 32: 127}[expected]
        else:
            expected, resume = min(distance, n), 137
        assert (width, first_link) == (expected, CODE+4*resume)
        longest = max(longest, count)
        assert vm.mem_read(base, len(history)) == current+expected_bytes+history[offset+length:]
        expected_visit = [(ctx, 66*2048, base, offset+length)] if visitor and pos+length == end else []
        assert visits == expected_visit
        if n == length:
            assert len(calls) <= 12
        if distance == 1 and offset == 0:
            # One byte clipped by the source boundary, then a full
            # twelve calls for the remaining 2047-byte fragment.
            assert len(calls) == 1+12
        assert vm.mem_read(RECORD+8, 4) == pack("<I", pos+length)
        for page in (65, 66):
            used = (pos-distance)//2048 <= page <= (pos+length-1-distance)//2048
            assert vm.mem_read(RECORD+512+2*page, 2) == pack("<H", 66 if last and used else 65535)
    assert longest == 120, longest
    print(f"Live paged matches passed {4*len(cases)} cases with up to {longest} steps to memcpy.")


def check_crossing_match():
    """Cross staggered page boundaries, including slot reuse and late rejection."""
    rng = Random(17)
    page = 2048
    pos, distance, length = 63*page + 512, 3072, 16384
    first = pos // page * page

    def visit(cpu):
        ctx, start, src, n = (cpu.reg_read(UC_RISCV_REG_A0+i) for i in range(4))
        assert visitor and ctx == observer
        assert start == int.from_bytes(cpu.mem_read(ctx, 4), "little") and start < end
        assert src == base + slots[start//page]*page
        assert n == min(page, pos+length-start)
        assert cpu.mem_read(RECORD+8, 4) == pack("<I", start+n)
        payload = bytes(cpu.mem_read(src, n))
        assert payload == logical[start:start+n]
        # Retain each complete span before its physical slot can be reused.
        cpu.mem_write(ctx+4+start-first, payload)
        cpu.mem_write(ctx, pack("<I", start+n))

    vm, base, run = match_machine(rng, visit)
    observer = base + 131072
    vm.mem_map(observer, 0x5000)
    history = rng.randbytes(64*page)
    cases = list(product((0, VISITOR), (None, 64, 70)))
    for visitor, stale in cases:
        slots = list(range(64)) + [17, 6, 31, 12, 3, 54, 25, 40]
        if visitor:
            # By page 67 the visitor and this match have both finished page 64.
            slots[67] = slots[64]
        if stale:
            # Evict the next source exactly when installing this destination.
            slots[stale] = slots[(stale*page-distance)//page]
        tape = sum(slot << (6*i) for i, slot in enumerate(slots[64:]))
        vm.mem_write(DATA, tape.to_bytes(6, "little"))
        vm.mem_write(RECORD, pack("<QIIQ", base, pos, pos+length, DATA))
        vm.mem_write(RECORD+24, pack("<64H", *range(64)))
        # The planner initializes one halfword per page. The decoding
        # entry uses the visitor in place of the table.
        last = 0 if visitor else RECORD+512
        uses = list(range(len(slots)))
        if last:
            vm.mem_write(last, pack("<72H", *uses))
        vm.mem_write(RECORD+152, pack("<QQQQ", base+first, visitor, observer if visitor else 0, last))
        vm.mem_write(observer, pack("<I", first) + bytes(pos+length-first))
        vm.mem_write(base, history)

        end = stale*page if stale else pos+length
        logical = bytearray(history[:pos])
        expected = bytearray(history)
        for i in range(pos, end):
            logical.append(logical[-distance])
            expected[slots[i//page]*page + i%page] = logical[-1]
            uses[(i-distance)//page] = i//page

        calls = run(distance, length, result=0 if stale else 1)
        # Each piece exceeds the two-end copy limit and fits in one seed.
        widths = [512] + [1024]*15 + [512]
        if stale:
            widths = widths[:2*(stale-63)]
        assert [call[2] for call in calls] == widths
        assert vm.mem_read(RECORD+8, 4) == pack("<I", end)
        owners = list(range(64))
        for i in range(64, end//page+1):
            owners[slots[i]] = i
        assert vm.mem_read(RECORD+24, 128) == pack("<64H", *owners)
        assert vm.mem_read(base, len(expected)) == expected
        if last:
            assert vm.mem_read(last, 2*len(uses)) == pack("<72H", *uses)
        seen = end if visitor else first
        assert vm.mem_read(observer, 4) == pack("<I", seen)
        observed = logical[first:seen] + bytes(pos+length-seen)
        assert vm.mem_read(observer+4, len(observed)) == observed
    print(f"Paged matches passed {len(cases)} crossing cases with slot reuse and stale rejection.")


def literal_memory(cpu, pc, dst, src, n):
    if n:
        data = bytes(cpu.mem_read(src, n)) if pc == MEMCPY else bytes([src])*n
        cpu.mem_write(dst, data)


def literal_streams(vm, work, kind, streams, total):
    # Canonical two-bit table with A=00, B=01 and C=1. Stream bits
    # are consumed from the high end, below the leading one marker.
    vm.mem_write(work+0x1400, pack("<4H", 0x4102, 0x4202, 0x4301, 0x4301))
    segment = (total+len(streams)-1)//len(streams)
    for i, bits in enumerate(streams):
        vm.mem_write(DATA+64*i, int("1"+bits, 2).to_bytes(len(bits)//8+1, "little"))

    def record(left, bits_left, stream, available):
        cursors = b"".join(pack("<QI4x", DATA+64*i, b) for i, b in enumerate(bits_left))
        return (pack("<QII", 0, kind, left) + cursors.ljust(64, b"\0") +
                pack("<III4x", stream, segment, available))

    return record, segment


def check_read_literals():
    # No entropy helper or external call is needed for these paths.
    vm, run = linked_machine("readLiterals", Random(640), (), None)
    vm.mem_write(RECORD, pack("<QQ", 0, 0))
    run((0, RECORD, 0, 0), 0)
    for byte in range(256):
        # Limit zero rejects every nonzero count. Only the zero-length
        # one-byte raw encoding fits without a payload.
        vm.mem_write(RECORD, pack("<QQ", DATA, 1))
        vm.mem_write(DATA, bytes([byte]))
        vm.mem_write(OUT+8, b"xxxx")
        run((0, RECORD, 0, OUT), int(byte == 0))
        assert vm.mem_read(OUT+8, 4) == pack("<I", byte & 3)

    for kind, (width, fmt, count) in product((0, 1), ((1, 0, 7), (2, 1, 35), (3, 3, 257))):
        header = ((count << (3 if width == 1 else 4)) | fmt << 2 | kind).to_bytes(width, "little")
        size = 1 if kind else count
        vm.mem_write(DATA, header + bytes(size) + b"tail")
        for limit, available, result in ((count-1, size, 0), (count, size-1, 0), (count, size+4, 1)):
            vm.mem_write(RECORD, pack("<QQ", DATA, width+available))
            run((0, RECORD, limit, OUT), result)
        assert vm.mem_read(OUT, 16) == pack("<QII", DATA+width, kind, count)
        assert vm.mem_read(RECORD, 16) == pack("<QQ", DATA+width+size, 4)
    frame = RECORD+64
    vm.mem_write(frame+8, pack("<I", 2))
    # The compressed fields have equal widths. Reject bad counts and
    # truncated payloads after consuming exactly the header.
    for fmt, width in ((0, 3), (1, 3), (2, 4), (3, 5)):
        shift = 4*width-2
        maximum = (1 << shift)-1
        for count, limit, size in ((0, maximum, 1), (maximum, maximum-1, 1),
                                   (maximum, maximum, maximum)):
            word = (size << (shift+4)) | (count << 4) | (fmt << 2) | 3
            vm.mem_write(DATA, word.to_bytes(width, "little") + b"\x80")
            vm.mem_write(RECORD, pack("<QQ", DATA, width+1))
            run((frame, RECORD, limit, OUT), 0)
            assert vm.mem_read(OUT+8, 8) == pack("<II", 3, count)
            assert vm.mem_read(RECORD, 16) == pack("<QQ", DATA+width, 1)

    # Format zero reuses the prior table without reading its entries.
    # Include both the marker-one shortcut and all long scan results.
    header = ((3 << 14) | (7 << 4) | 3).to_bytes(3, "little")
    for marker in range(256):
        vm.mem_write(DATA, header + bytes([0x23, 0x45, marker]) + b"tail")
        vm.mem_write(OUT, b"\xa5"*92)
        vm.mem_write(RECORD, pack("<QQ", DATA, 10))
        run((frame, RECORD, 7, OUT), int(marker != 0))
        assert vm.mem_read(RECORD, 16) == pack("<QQ", DATA+6, 4)
        assert vm.mem_read(OUT+80, 12) == pack("<III", 0, 7, 7)
        cursor = pack("<QI", DATA+3, 16+marker.bit_length()-1) if marker else b"\xa5"*12
        assert vm.mem_read(OUT+16, 12) == cursor

    # A zero-sized span has no marker. The last successful case above
    # also fails if the frame has no prior log.
    for kind in (2, 3):
        vm.mem_write(DATA, ((7 << 4) | kind).to_bytes(3, "little"))
        vm.mem_write(RECORD, pack("<QQ", DATA, 3))
        run((frame, RECORD, 7, OUT), 0)
        assert vm.mem_read(RECORD, 16) == pack("<QQ", DATA+3, 0)
    vm.mem_write(DATA, header + b"\x23\x45\xfftail")
    vm.mem_write(frame+8, pack("<I", 0))
    vm.mem_write(RECORD, pack("<QQ", DATA, 10))
    run((frame, RECORD, 7, OUT), 0)
    assert vm.mem_read(RECORD, 16) == pack("<QQ", DATA+6, 4)
    print("Literal loader matched all first bytes, flat cases, compressed bounds and all marker bytes.")


def check_jump_table():
    """Check the three little-endian lengths and all four installed cursors."""
    vm, run = linked_machine("readLiterals", Random(166), (), None)
    frame = RECORD+64
    vm.mem_write(frame+8, pack("<I", 2))
    checked = 0

    def load(count, jumps, parts, ok):
        nonlocal checked
        payload = pack("<3H", *jumps) + b"".join(parts)
        for fmt, width in ((1, 3), (2, 4), (3, 5)):
            word = (len(payload) << (4*width+2)) | (count << 4) | (fmt << 2) | 3
            wire = word.to_bytes(width, "little") + payload + b"tail"
            vm.mem_write(DATA, wire)
            vm.mem_write(RECORD, pack("<QQ", DATA, len(wire)))
            vm.mem_write(OUT, b"\xa5"*92)
            run((frame, RECORD, count, OUT), int(ok))
            checked += 1
            assert vm.mem_read(RECORD, 16) == pack("<QQ", DATA+len(wire)-4, 4)
            if not ok:
                continue
            segment = (count+3)//4
            assert vm.mem_read(OUT+80, 12) == pack("<III", 0, segment, segment)
            ptr = DATA+width+6
            for i, part in enumerate(parts):
                bits = 8*(len(part)-1)+part[-1].bit_length()-1
                assert vm.mem_read(OUT+16+16*i, 12) == pack("<QI", ptr, bits)
                ptr += len(part)

    jumps = (257, 2, 3)
    parts = [bytes(256)+b"\x80", b"\x34\x01", b"\x12\x34\x07", b"\x01"]
    for count in (5, 6, 7, 8, 9, 10):
        for last in (b"\x01", b"\x02"):
            load(count, jumps, parts[:3]+[last], count >= 6 and
                 (count not in (6, 9) or last == b"\x01"))
    for i in range(4):
        broken = parts.copy()
        broken[i] = bytes(len(parts[i]))
        load(10, jumps, broken, False)
        broken[i] = b""
        load(10, tuple(map(len, broken[:3])), broken, False)
        if i < 3:
            over = list(jumps)
            over[i] = 65535
            load(10, over, parts, False)
    print(f"Four-stream loader matched {checked} jump table and marker cases.")


def check_copy_literals():
    rng = Random(163)
    lit, work = RECORD+64, 0x30000
    pending = None

    def host(cpu, pc, link, steps):
        nonlocal pending
        dst, src, n = (cpu.reg_read(UC_RISCV_REG_A0+i) for i in range(3))
        assert pending == (pc, link, dst, src, n)
        pending = None
        literal_memory(cpu, pc, dst, src, n)

    vm, run = linked_machine("copyLiterals", rng, (MEMCPY, MEMSET), host)
    vm.mem_map(work, 0x3000)
    frame = pack("<QI52x", work, 2)
    vm.mem_write(RECORD, frame)

    def check(n, before, after, output, result=1, call=None):
        nonlocal pending
        pending = call
        if before is not None:
            vm.mem_write(lit, before)
        vm.mem_write(OUT-1, b"\xa5"*(n+2))
        run((RECORD, lit, OUT, n), result)
        assert pending is None
        assert vm.mem_read(RECORD, len(frame)+len(after)) == frame+after
        assert vm.mem_read(OUT-1, n+2) == b"\xa5"+output+b"\xa5"*(n+1-len(output))

    plain = b"\xf3"+rng.randbytes(31)
    vm.mem_write(DATA, plain)
    for kind, n in product((0, 1), (0, 1, 17)):
        before = pack("<QII80x", DATA, kind, len(plain))
        after = pack("<QII80x", DATA if kind else DATA+n, kind, len(plain)-n)
        if kind:
            check(n, before, after, plain[:1]*n, call=(MEMSET, CODE+0x5c, OUT, plain[0], n))
        else:
            call = None if n == 1 else (MEMCPY, CODE+0xac, OUT, DATA, n)
            check(n, before, after, plain[:n], call=call)

    word = "0001110100"  # ABCCBA
    four = (word, "01"*6, "1"*6, "00"*4)
    cases = [
        (2, (word,), 6, 0, b"", (10,), 0, 1),
        (2, (word*7,), 42, 6, b"ABCCBA", (60,), 0, 1),
        (3, (word*7,), 42, 42, b"ABCCBA"*7, (0,), 1, 1),
        # The fourth stream has only a marker. Stop before entering it.
        (3, ("111", "00"*3, "01"*3, ""), 9, 9, b"CCCAAABBB", (0, 0, 0, 0), 3, 1),
        (2, four, 22, 8, b"ABCCBABB", (0, 8, 6, 8), 1, 1),
        (3, four, 22, 22, b"ABCCBA"+b"B"*6+b"C"*6+b"A"*4, (0, 0, 0, 0), 4, 1),
        # The sixth symbol is written before the second group's bit check fails.
        (2, (word[:-1],), 6, 6, b"ABCCBA", (1,), 0, 0),
        # A leftover bit in stream two stops the copy before stream three.
        (3, (word, "01"*6+"1", *four[2:]), 22, 15, b"ABCCBA"+b"B"*6, (0, 1, 6, 8), 1, 0),
    ]

    for kind, streams, total, n, output, remaining, index, result in cases:
        record, segment = literal_streams(vm, work, kind, streams, total)
        before = record(total, map(len, streams), 0, segment)
        available = min(total, (index+1)*segment)-len(output)
        after = record(total-len(output), remaining, index, available)
        check(n, before, after, output, result)
    # Keep the actual cursor record across calls, including an exact
    # boundary followed by a zero-length request and a two-stream read.
    record, segment = literal_streams(vm, work, 3, four, 22)
    vm.mem_write(lit, record(22, map(len, four), 0, segment))
    check(2, None, record(20, (6, 12, 6, 8), 0, 4), b"AB")
    boundary = record(16, (0, 12, 6, 8), 1, 6)
    check(4, None, boundary, b"CCBA")
    check(0, None, boundary, b"")
    check(10, None, record(6, (0, 0, 2, 8), 2, 2), b"B"*6+b"C"*4)
    check(6, None, record(0, (0, 0, 0, 0), 4, 0), b"CCAAAA")
    print(f"Literal copies passed 6 raw and RLE cases, {len(cases)} Huffman cases "
          "and 5 successive requests.")


def check_emit_literals():
    """Compare the inlined loops with copyLiterals on each scheduled fragment."""
    rng = Random(378)
    page, work, base = 2048, 0x30000, 0x40000
    out, lit, tape = RECORD+64, RECORD+256, RECORD+512
    frame = pack("<QI52x", work, 2)
    history = rng.randbytes(64*page)
    slots = [*range(64), 45, 45]  # The second packed choice reuses the first.
    pending = []

    def reference_host(cpu, pc, link, steps):
        args = tuple(cpu.reg_read(UC_RISCV_REG_A0+i) for i in range(3))
        assert link == CODE+(0xac if pc == MEMCPY else 0x5c)
        pending.append((pc, args, output(), None))
        literal_memory(cpu, pc, *args)

    def emit_host(cpu, pc, link, steps):
        target, args, record, seen = pending.pop(0)
        assert pc == target and link == CODE+4*links[pc]
        assert tuple(cpu.reg_read(UC_RISCV_REG_A0+i) for i in range(len(args))) == args
        assert cpu.mem_read(out, len(record)) == record
        if pc == VISITOR:
            assert cpu.mem_read(args[2], args[3]) == seen
        else:
            literal_memory(cpu, pc, *args)

    ref, copy = linked_machine("copyLiterals", rng, (MEMCPY, MEMSET), reference_host)
    vm, emit = linked_machine("emitLiterals", rng, (MEMCPY, MEMSET, VISITOR), emit_host)
    for cpu in (ref, vm):
        cpu.mem_map(work, 0x3000)
        cpu.mem_map(base, len(history))
        cpu.mem_write(RECORD, frame)

    # A short Huffman stream fails after writing the last symbol. The
    # paged variant has already finished and visited the previous page.
    boundary = 64*page
    cases = [(paged, boundary-6 if paged else 19, kind, n, VISITOR if paged else 0, bad)
             for paged in (False, True) for kind, n, bad in
             ((0, 0, False), (0, 1, False), (0, 12, False), (1, 12, False),
              (2, 12, False), (3, 12, True))]
    cases.extend([(True, 63*page, 0, page+2, 0, False),
                  (True, boundary-1, 0, page+4, VISITOR, False),
                  (True, boundary, 1, page+1, VISITOR, False)])
    for paged, pos, kind, n, visitor, bad in cases:
        links = {VISITOR: 39, MEMCPY: 199 if paged else 354, MEMSET: 85 if paged else 231}
        size = max(pos+n, boundary+1 if paged else 0)
        choices = slots[64:(size+page-1)//page]
        packed = sum(slot << (6*i) for i, slot in enumerate(choices))
        vm.mem_write(tape, packed.to_bytes(2, "little"))
        owners = [65535]*64
        current, ctx = 0, rng.getrandbits(64)
        if paged:
            for i in range((pos+page-1)//page):
                owners[slots[i]] = i
                current = base+slots[i]*page

        def output():
            return pack("<QIIQ64H4Q", base, pos, size, tape if paged else 0,
                        *owners, current, visitor, ctx, 0)

        vm.mem_write(out, output())
        plain = b"\xf3"+rng.randbytes(n)
        for cpu in (ref, vm):
            cpu.mem_write(base, history)
            if kind < 2:
                cpu.mem_write(DATA, plain)
                before = pack("<QII80x", DATA, kind, len(plain))
            else:
                bits = ("0001110100"*2)[:20-int(bad)]
                record, segment = literal_streams(cpu, work, kind, (bits,), n)
                before = record(n, (len(bits),), 0, segment)
            cpu.mem_write(lit, before)

        left = n
        while left:
            width = min(left, page-pos%page) if paged else left
            if paged:
                if pos%page == 0:
                    slot = slots[pos//page]
                    owners[slot] = pos//page
                    current = base+slot*page
                dst = current+pos%page
            else:
                dst = base+pos
                pos += width  # Contiguous output advances even on failure.
            failed = bad and width == left
            copy((RECORD, lit, dst, width), int(not failed))
            left -= width
            if paged and not failed:
                pos += width
                if visitor and (pos%page == 0 or pos == size):
                    start = (pos-1)//page*page
                    args = (ctx, start, current, pos-start)
                    pending.append((VISITOR, args, output(), ref.mem_read(current, pos-start)))
        emit((RECORD, out, lit, n), int(not bad))
        assert not pending
        assert vm.mem_read(RECORD, len(frame)) == frame
        assert vm.mem_read(out, 184) == output()
        assert vm.mem_read(lit, 96) == ref.mem_read(lit, 96)
        assert vm.mem_read(base, len(history)) == ref.mem_read(base, len(history))
    print(f"Literal emission matched {len(cases)} contiguous and paged cases.")


def check_loaded_pages():
    """Hand the loader's RAM directly to the paged emitter at a slot change."""
    rng = Random(132)
    page, work, base = 2048, 0x30000, 0x40000
    reader, lit, tape = RECORD+64, RECORD+96, RECORD+192
    boundary, slot = 64*page, 45
    history = rng.randbytes(boundary)
    table = pack("<4H", 0x4102, 0x4202, 0x4301, 0x4301)
    visits = []

    def host(cpu, pc, link, steps):
        if pc != VISITOR:
            assert link == CODE+4*(199 if pc == MEMCPY else 85)
            literal_memory(cpu, pc, *(cpu.reg_read(UC_RISCV_REG_A0+i) for i in range(3)))
            return
        ctx, pos, ptr, size = (cpu.reg_read(UC_RISCV_REG_A0+i) for i in range(4))
        assert ctx == 17 and link == CODE+4*39
        visits.append((pos, ptr, bytes(cpu.mem_read(ptr, size))))

    loader, load = linked_machine("readLiterals", rng, (), None)
    emitter, emit = linked_machine("emitLiterals", rng, (VISITOR, MEMCPY, MEMSET), host)
    for cpu in (loader, emitter):
        cpu.mem_map(work, 0x3000)
        cpu.mem_map(base, boundary)

    loader.mem_write(tape, bytes([slot]))
    loader.mem_write(base, history)
    # A=00, B=01, C=1. The leading one bit is the reverse marker.
    # All cases parse. Truncated symbols fail only after page 63.
    jumps = pack("<3H", 1, 1, 1)
    reused = [
        (0, 3, b"\x23", b"ABC"),
        (0, 3, b"\x11", None),
        (1, 6, jumps+b"\x11\x0c\x0b\x01", b"ABCABC"),
        (1, 6, jumps+b"\x11\x0c\x04\x01", None),
        (2, 7, jumps+b"\x11\x0c\x0b\x03", b"ABCABCC"),
        (2, 7, jumps+b"\x11\x0c\x0b\x01", None),
        (3, 9, jumps+b"\x23\x2c\x31\x01", b"ABCBCACAB"),
    ]
    # Exercise the flat paths both with and without a previous table.
    # A zero-length run still consumes one byte of repeated data.
    cases = [(False, 0, b"\x00", b""), (False, 0, b"\x01Z", b"")]
    for present in (False, True):
        cases.append((present, 4, b"\x20ABCD", b"ABCD"))
        cases.append((present, 4, b"\x21A", b"AAAA"))
    for fmt, count, payload, decoded in reused:
        width = max(3, fmt+2)
        word = (len(payload) << (4*width+2)) | (count << 4) | (fmt << 2) | 3
        cases.append((True, count, word.to_bytes(width, "little")+payload, decoded))

    for present, count, section, decoded in cases:
        size = boundary+max(1, count-1)
        loader.mem_write(RECORD, pack("<QI", work if present else 0, 2 if present else 0))
        entries = table if present else bytes(len(table))
        loader.mem_write(work+0x1400, entries)
        loader.mem_write(OUT, pack("<QIIQ64H4Q", base, boundary-1, size, tape,
                                   *range(64), base+63*page, VISITOR, 17, 0))
        wire = section+b"\x00"
        loader.mem_write(DATA, wire)
        loader.mem_write(reader, pack("<QQ", DATA, len(wire)))
        loader.mem_write(lit, b"\xa5"*96)
        load((RECORD, reader, count, lit), 1)
        assert loader.mem_read(reader, 16) == pack("<QQ", DATA+len(wire)-1, 1)
        for addr, length in ((RECORD, STACK-RECORD), (work, 0x3000), (base, boundary)):
            emitter.mem_write(addr, bytes(loader.mem_read(addr, length)))
        n = int.from_bytes(emitter.mem_read(lit+12, 4), "little")
        assert n == count
        ok = decoded is not None
        visits.clear()
        emit((RECORD, OUT, lit, n), int(ok))
        expected = [(63*page, base+63*page, history[-page:-1]+b"A")] if n else []
        if ok:
            if n:
                expected.append((boundary, base+slot*page, decoded[1:]))
            else:
                assert emitter.mem_read(base, boundary) == history
            assert emitter.mem_read(lit+12, 4) == bytes(4)
        assert visits == expected
        assert emitter.mem_read(OUT+8, 4) == pack("<I", boundary-1+n if ok else boundary)
        assert emitter.mem_read(work+0x1400, len(entries)) == entries
    print(f"Literal load and emission matched {len(cases)} page delivery and late failure cases.")


def wires(rng):
    # Exercise every possible final byte, plus every truncated prefix.
    for n in range(5):
        for high in (128, 255):
            prefix = bytes([high])*n
            yield prefix
            for b in range(256):
                yield prefix + bytes([b]) + b"\x9a\x01"
    for _ in range(2500):
        yield rng.randbytes(rng.randrange(10))


def uleb(vm, rng):
    for wire in wires(rng):
        pos = rng.randrange(100)
        end = pos + len(wire)
        vm.mem_write(RECORD, pack("<QQQ", DATA, end, pos))
        vm.mem_write(DATA+pos, wire)
        events = [(UC_MEM_READ, RECORD+8, 8, end), (UC_MEM_READ, RECORD+16, 8, pos)]
        if wire:
            events.append((UC_MEM_READ, RECORD, 8, DATA))
        value = 0
        accepted = False
        for i, b in enumerate(wire[:5]):
            events.append((UC_MEM_WRITE, RECORD+16, 8, pos+i+1))
            events.append((UC_MEM_READ, DATA+pos+i, 1, b))
            value += (b % 128) * 128**i
            if b < 128:
                accepted = (b != 0 or i == 0) and value < 2**32
                break
        if accepted:
            events.append((UC_MEM_WRITE, OUT, 4, value))
        yield (RECORD, OUT), int(accepted), events


def abi_word(value):
    # RV64 sign-extends even unsigned 32-bit arguments and results.
    return value + (2**64 - 2**32 if value >= 2**31 else 0)


def little(order):
    def cases(vm, rng):
        for high in range(256):
            data = rng.randbytes(len(order) - 1) + bytes([high])
            p = DATA + high % 4
            vm.mem_write(p, data)
            events = [(UC_MEM_READ, p+i, 1, data[i]) for i in order]
            yield (p,), abi_word(int.from_bytes(data, "little")), events
    return cases


def take(vm, rng):
    for left in (0, 1, 255, 4096):
        for n in (0, left//2, left, left+1, 2**64-1):
            vm.mem_write(RECORD, pack("<QQ", DATA, left))
            events = [(UC_MEM_READ, RECORD+8, 8, left)]
            if n <= left:
                events.extend([(UC_MEM_READ, RECORD, 8, DATA),
                               (UC_MEM_WRITE, RECORD, 8, DATA+n),
                               (UC_MEM_WRITE, RECORD+8, 8, left-n)])
            yield (RECORD, n), DATA if n <= left else 0, events


def smaller(vm, rng):
    values = (0, 1, 2**31-1, 2**31, 2**32-1)
    for x in values:
        for y in values:
            yield (abi_word(x), abi_word(y)), abi_word(min(x, y)), []


def resolve_offset(vm, rng):
    # Direct offsets subtract three. Cross the sign bit in both input and result.
    values = (1, 2, 3, 4, 7, 2**31-1, 2**31, 2**31+2, 2**31+3, 2**32-1)
    histories = ((1, 4, 8), (2**31, 2**32-1, 1), (2**31+1, 1, 2**31-1),
                 (2**32-1, 2**31-1, 2**31))
    for recent, value, no_literals in product(histories, values, (0, 1)):
        vm.mem_write(RECORD, pack("<III", *recent))
        events = []
        if value <= 3:
            index = value-1+no_literals
            # Code 3 without literals decrements the first offset, even to zero.
            source = 0 if index == 3 else index
            distance = recent[source] - int(index == 3)
            events.append((UC_MEM_READ, RECORD+4*source, 4, recent[source]))
        else:
            index = 3
            distance = value-3
        if index > 1:
            events.extend([(UC_MEM_READ, RECORD+4, 4, recent[1]),
                           (UC_MEM_WRITE, RECORD+8, 4, recent[1])])
        if index:
            events.extend([(UC_MEM_READ, RECORD, 4, recent[0]),
                           (UC_MEM_WRITE, RECORD, 4, distance),
                           (UC_MEM_WRITE, RECORD+4, 4, recent[0])])
        yield (abi_word(value), no_literals, RECORD), abi_word(distance), events


def fields(vm, rng):
    for width in range(33):
        for word in (0, 2**64-1, 2**63, rng.getrandbits(64)):
            vm.mem_write(RECORD, pack("<Q", word))
            events = [(UC_MEM_READ, RECORD, 8, word),
                      (UC_MEM_WRITE, RECORD, 8, (word << width) % 2**64)]
            yield (RECORD, width), abi_word(word >> (64-width)), events


def floor_log2(vm, rng):
    for k in range(32):
        for low in (0, 2**k-1, rng.getrandbits(k)):
            yield (abi_word(2**k + low),), k, []


def start_bits(vm, rng):
    yield (RECORD, DATA, 0), 0, []
    for size in (1, 4096):
        for last in range(256):
            end = DATA + size - 1
            vm.mem_write(end, bytes([last]))
            read = (UC_MEM_READ, end, 1, last)
            events = [read]
            if last:
                left = 8*(size-1) + last.bit_length()-1
                events.extend([(UC_MEM_WRITE, RECORD, 8, DATA), read,
                               (UC_MEM_WRITE, RECORD+8, 4, left)])
            yield (RECORD, DATA, size), int(last != 0), events


def header(pos, left):
    return [(UC_MEM_READ, RECORD+8, 8, pos+left), (UC_MEM_READ, RECORD+16, 8, pos)]


def reader(vm, data, pos, left):
    vm.mem_write(RECORD, pack("<QQQ", data, pos+left, pos))
    return header(pos, left)


def marker(vm, wire, pos):
    events = reader(vm, DATA, pos, len(wire))
    if wire:
        vm.mem_write(DATA+pos, wire)
        events.extend([(UC_MEM_READ, RECORD, 8, DATA),
                       (UC_MEM_WRITE, RECORD+16, 8, pos+1),
                       (UC_MEM_READ, DATA+pos, 1, wire[0])])
    return events


def rs_byte(vm, rng):
    yield (RECORD, OUT), 0, marker(vm, b"", 0)
    for b in range(256):
        events = marker(vm, bytes([b]), rng.randrange(100))
        events.append((UC_MEM_WRITE, OUT, 1, b))
        yield (RECORD, OUT), 1, events


def rs_take(vm, rng):
    for data, pos, left in ((0, 0, 0), (DATA, 17, 0), (DATA, 0, 1), (DATA, 21, 256)):
        for out in (0, OUT):
            for n in sorted({0, left//2, left, left+1, 2**64-1}):
                events = reader(vm, data, pos, left)
                if n <= left:
                    if out:
                        events.extend([(UC_MEM_READ, RECORD, 8, data),
                                       (UC_MEM_WRITE, out+8, 8, n),
                                       (UC_MEM_READ, RECORD+16, 8, pos),
                                       (UC_MEM_WRITE, out, 8, data+pos if data else 0)])
                    events.append((UC_MEM_WRITE, RECORD+16, 8, pos+n))
                yield (RECORD, n, out), int(n <= left), events


def rs_compact(vm, rng):
    yield (RECORD, OUT), 0, marker(vm, b"", 13)
    for b in range(253):
        events = marker(vm, bytes([b]) + rng.randbytes(8), rng.randrange(100))
        events.append((UC_MEM_WRITE, OUT, 8, b))
        yield (RECORD, OUT), 1, events
    for tag, width, lower in ((253, 2, 253), (254, 4, 2**16), (255, 8, 2**32)):
        for n in range(width):
            wire = bytes([tag]) + rng.randbytes(n)
            yield (RECORD, OUT), 0, marker(vm, wire, rng.randrange(100))
        values = [0, lower-1, lower, lower+1, 2**(8*width)-1]
        values.extend(rng.getrandbits(8*width) for _ in range(128))
        for value in values:
            pos = rng.randrange(100)
            payload = value.to_bytes(width, "little")
            events = marker(vm, bytes([tag]) + payload + rng.randbytes(3), pos)
            events.append((UC_MEM_WRITE, RECORD+16, 8, pos+1+width))
            events.extend((UC_MEM_READ, DATA+pos+1+i, 1, b) for i, b in enumerate(payload))
            # A complete nonminimal integer is stored even on rejection.
            events.append((UC_MEM_WRITE, OUT, 8, value))
            yield (RECORD, OUT), int(value >= lower), events


def skip_literal(vm, rng):
    for left in (0, 1, 255, 1024):
        for n in sorted({0, left, left+1, 2**32, 2**64-1}):
            pos = rng.randrange(100)
            events = reader(vm, DATA, pos, left)
            if n <= left:
                # rs_take reads the fields again after the caller's length guard.
                events.extend(header(pos, left))
                events.append((UC_MEM_WRITE, RECORD+16, 8, pos+n))
            yield (RECORD, n), int(n <= left), events


def vectors():
    for prefix in (0, 1, 4):
        if prefix:
            yield prefix, bytes(prefix-1)
        yield prefix, bytes(prefix)
        for n in (0, 1, 127, 128, 255):
            start = bytes(prefix) + bytes([n])
            yield prefix, start + bytes(n)
            if n:
                yield prefix, start + bytes(n-1)
    for prefix in (2**31, 2**32-1):
        yield prefix, b""


def skip_vector(vm, rng):
    for prefix, wire in vectors():
        pos = rng.randrange(100)
        events = reader(vm, DATA, pos, len(wire))
        if wire:
            vm.mem_write(DATA+pos, wire)
        accepted = False
        if prefix <= len(wire):
            pos += prefix
            left = len(wire)-prefix
            events.append((UC_MEM_WRITE, RECORD+16, 8, pos))
            events.extend(header(pos, left))
            if left:
                n = wire[prefix]
                events.extend([(UC_MEM_READ, RECORD, 8, DATA),
                               (UC_MEM_WRITE, RECORD+16, 8, pos+1),
                               (UC_MEM_READ, DATA+pos, 1, n),
                               (UC_MEM_WRITE, STACK-17, 1, n),
                               (UC_MEM_READ, STACK-17, 1, n)])
                events.extend(header(pos+1, left-1))
                accepted = n <= left-1
                if accepted:
                    events.append((UC_MEM_WRITE, RECORD+16, 8, pos+1+n))
        yield (RECORD, abi_word(prefix)), int(accepted), events


def look(vm, rng):
    for data in (bytes(64), b"\xff"*64, rng.randbytes(64)):
        vm.mem_write(DATA, data)
        bits = int.from_bytes(data, "little")
        for left in range(len(data)*8 + 1):
            vm.mem_write(RECORD, pack("<QI", DATA, left))
            n = (left + 7) // 8
            events = [(UC_MEM_READ, RECORD+8, 4, left)]
            if n:
                events.append((UC_MEM_READ, RECORD, 8, DATA))
                for i in range(max(n-8, 0), n):
                    events.append((UC_MEM_READ, DATA+i, 1, data[i]))
            # The low padding is zero even if earlier bytes exist.
            value = ((bits << 64) >> left) % 2**64
            yield (RECORD,), value & ~((1 << (8*n-left)) - 1), events


def prefix_bodies(rng):
    yield b""
    for tag in range(256):
        yield bytes([tag])
        yield bytes([tag, 1])
    yield bytes([1, 42, 42])  # unpaged payload longer than declared
    yield bytes([254, 1, 2, 3])
    for size in (252, 253, 65535):
        yield bytes([253]) + size.to_bytes(2, "little") + b"x"
    for size in (65535, 65536, 131072, 131073, 133121, 135169, 137217,
                 4_000_000, 4_000_001, 2**32-1):
        prefix = bytes([254]) + size.to_bytes(4, "little")
        yield prefix + b"x"
        if 131072 < size <= 4_000_000:
            bits = 6*((size+2047)//2048-64)
            tape = rng.getrandbits(bits).to_bytes((bits+7)//8, "little")
            yield prefix + tape[:-1]
            yield prefix + tape
            yield prefix + tape + b"x"
            if bits%8:
                yield prefix + tape[:-1] + bytes([tape[-1] | 128]) + b"x"


def prefix_events(events, p, tape, data, length, wire):
    events.append((UC_MEM_READ, p, 8, data))
    if not data:
        return 0
    events.append((UC_MEM_READ, p+8, 8, length))
    if not 0 < length < 4_000_000:
        return 0
    tag = wire[0]
    used = 1
    events.extend([(UC_MEM_WRITE, p, 8, data+used), (UC_MEM_WRITE, p+8, 8, length-used),
                   (UC_MEM_READ, data, 1, tag)])
    if tag in (0, 255):
        return 0
    size = tag
    if tag >= 253:
        used += 2 if tag == 253 else 4
        if used > length:
            return 0
        events.extend([(UC_MEM_WRITE, p, 8, data+used), (UC_MEM_WRITE, p+8, 8, length-used)])
        order = (0, 2, 1) if tag == 253 else (0, 2, 1, 4, 3)
        events.extend((UC_MEM_READ, data+i, 1, wire[i]) for i in order)
        size = int.from_bytes(wire[1:used], "little")
        if not (253 if tag == 253 else 65536) <= size <= 4_000_000:
            return 0
    events.append((UC_MEM_WRITE, tape, 8, 0))
    if size > 131072:
        bits = 6*((size+2047)//2048-64)
        start = data+used
        used += (bits+7)//8
        if used > length:
            return 0
        events.extend([(UC_MEM_READ, p, 8, start), (UC_MEM_WRITE, p, 8, data+used),
                       (UC_MEM_WRITE, p+8, 8, length-used), (UC_MEM_WRITE, tape, 8, start)])
        if bits%8:
            events.append((UC_MEM_READ, data+used-1, 1, wire[used-1]))
            if wire[used-1] >> (bits%8):
                return 0
    elif length-used > size:
        return 0
    return size if used < length else 0


def prefix_cases(vm, rng):
    yield 0, 1, b""
    for length in (4_000_000, 2**64-1):
        yield DATA, length, b""
    for wire in prefix_bodies(rng):
        if wire:
            vm.mem_write(DATA, wire)
        yield DATA, len(wire), wire


def read_prefix(vm, rng):
    for data, length, wire in prefix_cases(vm, rng):
        vm.mem_write(RECORD, pack("<QQ", data, length))
        events = []
        size = prefix_events(events, RECORD, OUT, data, length, wire)
        yield (RECORD, OUT), size, events


def z16_size(vm, rng):
    for data, length, wire in prefix_cases(vm, rng):
        for out in (0, OUT):
            events = [(UC_MEM_WRITE, STACK-32, 8, data), (UC_MEM_WRITE, STACK-24, 8, length)]
            size = prefix_events(events, STACK-32, STACK-40, data, length, wire)
            if size and out:
                events.append((UC_MEM_WRITE, out, 8, size))
            yield (data, length, out), int(bool(size and out)), events


def advance(vm, rng):
    # Exercise both page boundaries and a final partial page. Visit
    # arguments cover the entire page even after an earlier fragment.
    for visitor in (0, VISITOR):
        for pos in (0, 23, 2047, 2048, 2071, 3_999_993):
            room = min(2048-pos%2048, 4_000_000-pos)
            for n in sorted({1, room, rng.randint(1, room)}):
                stop = pos+n
                for size in sorted({stop, 4_000_000}):
                    vm.mem_write(RECORD+8, pack("<II", pos, size))
                    vm.mem_write(RECORD+152, pack("<QQQ", DATA, visitor, OUT))
                    events = [(UC_MEM_READ, RECORD+8, 4, pos),
                              (UC_MEM_READ, RECORD+160, 8, visitor),
                              (UC_MEM_WRITE, RECORD+8, 4, stop)]
                    if visitor and stop%2048:
                        events.append((UC_MEM_READ, RECORD+12, 4, size))
                    result = RECORD
                    if visitor and (stop%2048 == 0 or stop == size):
                        start = pos-pos%2048
                        events.extend([(UC_MEM_READ, RECORD+152, 8, DATA),
                                       (UC_MEM_READ, RECORD+168, 8, OUT)])
                        result = (OUT, start, DATA, stop-start)
                    yield (RECORD, n), result, events


def charges(repeat):
    def cases(vm, rng):
        for n in (range(256) if repeat else (0, 1, 2**31, 2**32-1, 2**32, 2**64-1)):
            cost = (n+7)//8 if repeat else n
            for left in sorted({0, max(0, cost-1), cost, 2**32-1}):
                if left >= 2**32:
                    continue
                for spent in (0, 2**31, 2**32-1):
                    vm.mem_write(RECORD+16, pack("<II", spent, left))
                    if repeat and n == 0:
                        yield (RECORD, n), 0, []
                        continue
                    events = [(UC_MEM_READ, RECORD+20, 4, left)]
                    if cost <= left:
                        events.extend([(UC_MEM_READ, RECORD+16, 4, spent),
                                       (UC_MEM_WRITE, RECORD+16, 4, (spent+cost) % 2**32),
                                       (UC_MEM_WRITE, RECORD+20, 4, left-cost)])
                    yield (RECORD, n), int(cost <= left), events
    return cases


def prices(values, rate):
    def cases(vm, rng):
        for args in values:
            yield args, rate(*args), []
    return cases


def blocks(n):
    return (n+9+63)//64


def units(n, width=8):
    return (n+width-1)//width


def declared_chain(pre, parts, width, size, rounds):
    return 1 + units(parts+2) + rounds*blocks(pre+width+size) + units(max(0, rounds-1)*parts)


def check_prices():
    lengths = (0, 1, 7, 8, 55, 56, 63, 64, 65, 520, 1024)
    sizes = (*lengths, 4_000_000, 2**64-73)
    paths = list(product((32, 55, 56, 64, 600), (0, 1, 6, 7, 127), (0, 1)))
    chains = list(product((0, 55, 56, 63, 64, 520), (0, 6, 7, 62), (0, 8), (1, 32),
                          (0, 1, 2, 255)))
    rng = Random(72)
    execute("units", 4, prices(product(sizes, (1, 8, 64)), units), rng)
    execute("blocks", 3, prices(product(sizes), blocks), rng)
    execute("vectorWork", 6, prices(product(sizes, (0, 7, 8, 62)),
                                   lambda n, k: blocks(n) + units(k)), rng)
    execute("pathBlocks", 14, prices(((p, s, d, f) for p, d, f in paths for s in (1, 32)),
                                    lambda p, s, d, f: d*blocks(p) + f*blocks(p-s)), rng)
    execute("declaredPathWork", 15, prices(paths,
            lambda p, d, f: 1 + units(2+d) + (d+f)*(blocks(p)+1)), rng)
    execute("declaredChainWork", 26, prices(chains, declared_chain), rng)


def memory_image():
    root = Path(__file__).parent / "sail/Libc"
    words = (root / "Words.lean").read_text().split("def words : List Nat := [")[1].split("]")[0]
    return b"".join(pack("<I", int(x, 16)) for x in words.split(","))


def release_image():
    source = (Path(__file__).parent / "RegScript/RV/Verifier/Image.lean").read_text()
    addresses = {name: int(addr, 16) for name, addr in
                 re.findall(r"^def (\w+) : Nat := (0x[0-9a-f]+)$", source, re.M)}
    arrays = {name: [int(n, 16) for n in values.split(",")] for name, values in
              re.findall(r"^def (\w+) : List Nat := \[([^\]]+)\]", source, re.M)}
    blocks = source.split("def blocks : List (List Nat) := [")[1].split("]")[0].split(",")
    text = b"".join(pack("<I", w) for name in blocks for w in arrays[name.strip()])
    return addresses, text, bytes(arrays["rodata"]), memory_image()


def extension_image():
    """Link the opt-in implementation in isolation from the committed images."""
    from tempfile import TemporaryDirectory
    import check_rv64 as rv

    with TemporaryDirectory() as directory:
        work = Path(directory).resolve()
        (work / "string.h").write_text(rv.STRING_H)
        (work / "stdlib.h").write_text(rv.STDLIB_H)
        text, const, data, entries = rv.verifier(work, extensions=True)
        addresses = dict(zip(rv.PUBLIC + rv.LIBC, entries, strict=True))
        addresses["dataAddress"] = const
        libc = (work / "linked.bin").read_bytes()[rv.MEMORY_BASE - CODE:]
        return addresses, text, data, libc


def check_extensions(vm, invoke, args, ticks, fields):
    """Use explicit receipts and independently hashed equality literals."""
    def run(program, allowance, expected=None, stream=b""):
        vm.mem_write(DATA+1, program)
        if stream:
            vm.mem_write(DATA+2048, stream)
        vm.mem_write(args[2], pack("<6Q", DATA+2048, len(stream), DATA+1, len(program), DATA, 1))
        vm.mem_write(ticks, pack("<I", allowance))
        valid = invoke("rs_verify_pooled", *args, len(program), ticks, OUT)
        assert valid == (expected is not None), (program.hex(), allowance, valid)
        receipt = unpack("<5I", vm.mem_read(OUT, 20))
        assert receipt == (expected or (0, 0, 0, 0, 0)), (program.hex(), receipt, expected)
        assert vm.mem_read(ticks, 4) == pack("<I", receipt[1])

    def check(program, cost, dispatches, calls=0, blocks=0, stream=b""):
        spent = units(len(program)) + cost
        run(program, spent, (spent, 0, dispatches, calls, blocks), stream)
        run(program, spent - 1, stream=stream)

    # Three pushed values, counted zero, a two-sided trim and ALL.
    program = bytes.fromhex("00 2f 01 61 2f 01 62 2f 01 63")
    for trim, count in [("5f001010", 3), ("5f001111", 1), ("5f80", 0)]:
        program += bytes.fromhex(trim + "b090 c088") + pack(">Q", count)
    check(program, 3 * 2 + 3 * 4, 12)

    # Read and fold another input's siblings from the front. Verify the
    # resulting root using hashlib, independently of the linked SHA-256.
    tag = sha256(b"TapBranch").digest()
    leaf, low, high = b"b" * 32, bytes(32), b"\xff" * 32
    fields[6, 1], fields[13, 1] = leaf, low + high
    parent = sha256(tag * 2 + low + leaf).digest()
    root = sha256(tag * 2 + parent + high).digest()
    path = bytes.fromhex("01 20 80 01 b0 30 06 11 cf 00 11 b1 90 b0 32 00 00 01 c0 a0")
    check(path + root, 1 + 5 + 9 + 1 + 11 + 5, 5, 2, 6)

    # Save two grouped pops in r0, then finalize in place with a suffix.
    program = bytes.fromhex("00 20 ff 10 2f 01 61 2f 01 62 10 00 02 00 81 10 1f 02 80 13 c0 a0")
    check(program + sha256(b"ab\x03").digest(), 1 + 2 + 2 + 4 + 5 + 5, 6, 2, 1)

    # A literal IV starts the stream. JOIN and UPDATE independently
    # encode an empty field and a single byte with big-endian lengths.
    framed = pack(">QQB", 0, 1, 3)
    check(bytes.fromhex("00 60 82 20 13 c0 91") + framed, 6 + 4, 2)
    program = bytes.fromhex("00 10 00 c3 20 20 13 10 0f 01 80 c0 90")
    check(program + sha256(framed).digest()[:16], 4 + 2 + 3, 3, 2, 1)

    # Even a zero-round chain consumes the witness element. The indexed
    # start reads exactly one digit in each iteration.
    program = bytes.fromhex("00 20 02 01 01 50 01 06 e1 ff 31 01 00 00 c1 81 62")
    check(program, 2 + 2 + 2 * 3 + 2, 5, stream=b"ab")
    run(program, 100, stream=b"a")

    for bad in ("00 5f c0", "00 b0 30 06 12", "00 10 00 02 00", "00 10 00 01 a0", "00 bf 32 00 00 10",
                "01 20 7f cf 00 11"):
        run(bytes.fromhex(bad), 100)
    print("Extended RV64 verifier matched stream, join, chain, bank and transaction operations, exact funding and rejection cases.")


def check_verifier(*, extensions=False):
    """Call verifier kernels with the linked memory routines and a mock host."""
    addresses, text, data, libc = extension_image() if extensions else release_image()
    vm = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    vm.mem_map(CODE, 0x10000)
    vm.mem_write(CODE, text)
    vm.mem_write(addresses["dataAddress"], data)
    vm.mem_protect(CODE, 0x10000, UC_PROT_READ | UC_PROT_EXEC)
    vm.mem_map(0x40000, 0x1000)
    vm.mem_write(0x40000, libc)
    vm.mem_map(RECORD, 0x3000)
    workspace, stack = 0x50000, 0x100000
    vm.mem_map(workspace, stack-workspace)
    auth, schnorr, done = 0x40200, 0x40204, 0x40208
    host, items, ticks = RECORD, RECORD+128, RECORD+256

    transaction, borrowed = 0x4020c, RECORD + 512
    fields = {}

    def set_host(pages=0):
        layout = pack("<QIII4x7Q", 0, 2, 0, 0, auth, 0, 0, 0, 0, schnorr, pages)
        vm.mem_write(host, layout + (pack("<Q", transaction) if extensions else b""))

    set_host()
    vm.mem_write(DATA, b"\xdb")
    calls = []

    def service(cpu, pc, size, data):
        if pc == addresses["malloc"]:
            assert cpu.reg_read(UC_RISCV_REG_A0) < stack - workspace - 0x20000
            cpu.reg_write(UC_RISCV_REG_A0, workspace)
        elif pc == addresses["free"]:
            assert cpu.reg_read(UC_RISCV_REG_A0) == 0
        elif pc == auth:
            cpu.reg_write(UC_RISCV_REG_A0, 1)
        elif pc == transaction:
            field, index, out = (cpu.reg_read(UC_RISCV_REG_A0+i) for i in (1, 2, 3))
            value = fields.get((field, index))
            if value is not None:
                cpu.mem_write(borrowed, value)
                cpu.mem_write(out, pack("<QQ", borrowed, len(value)))
            cpu.reg_write(UC_RISCV_REG_A0, int(value is not None))
        else:
            calls.append(pc)
            if verdict is not None:
                # After the curve and three spans, the result pointer is on the stack.
                ptr = int.from_bytes(cpu.mem_read(cpu.reg_read(UC_RISCV_REG_SP), 8), "little")
                cpu.mem_write(ptr, bytes([verdict]))
            cpu.reg_write(UC_RISCV_REG_A0, int(verdict is not None))

    services = [addresses["malloc"], addresses["free"], auth, schnorr]
    if extensions:
        services.append(transaction)
    for pc in services:
        vm.mem_write(pc, pack("<I", 0x00008067))
        vm.hook_add(UC_HOOK_CODE, service, begin=pc, end=pc)
    vm.mem_protect(0x40000, 0x1000, UC_PROT_READ | UC_PROT_EXEC)

    def invoke(name, *args):
        vm.reg_write(UC_RISCV_REG_SP, stack)
        vm.reg_write(UC_RISCV_REG_RA, done)
        for i, arg in enumerate(args):
            vm.reg_write(UC_RISCV_REG_A0+i, arg)
        before = [vm.reg_read(reg) for reg in PRESERVED if reg != UC_RISCV_REG_RA]
        vm.emu_start(addresses[name], done, count=2_000_000)
        assert vm.reg_read(UC_RISCV_REG_PC) == done
        assert [vm.reg_read(reg) for reg in PRESERVED if reg != UC_RISCV_REG_RA] == before
        return vm.reg_read(UC_RISCV_REG_A0)

    assert invoke("rs_workspace_create_memory", 1000) == workspace

    # LOADCURVE secp256k1, optional big-endian claim in r0, and zero-filled operands.
    def signature(selector, register=b""):
        return bytes.fromhex("00550000") + register + bytes([0xb0+selector, 0x24, 0x2c, 0x2e, 0x2c])

    args = (workspace, host, items, 3)
    if extensions:
        check_extensions(vm, invoke, args, ticks, fields)
        return
    for program, verdict, valid in [
        (b"\x00\x5a", None, True), (b"\x00\x5b", None, True),
        (signature(14), False, True), (signature(14), None, False),
        (signature(15), False, False), (signature(15), True, True),
        (signature(0, b"\x20\x08" + pack(">Q", 1)), True, True),
        (signature(0, b"\x20\x08" + pack(">Q", 2)), True, False),
        (signature(0, b"\x20\x01\x01"), True, False),
    ]:
        vm.mem_write(DATA+1, program)
        vm.mem_write(items, pack("<6Q", 0, 0, DATA+1, len(program), DATA, 1))
        budget = 4 * (164 + 5 + len(program))
        calls.clear()
        assert invoke("rs_verify", *args, OUT) == valid
        receipt = vm.mem_read(OUT, 20)
        vm.mem_write(ticks, pack("<I", budget))
        assert invoke("rs_verify_pooled", *args, len(program), ticks, OUT) == valid
        assert vm.mem_read(OUT, 20) == receipt
        assert vm.mem_read(ticks, 4) == receipt[4:8]
        assert calls == ([] if len(program) == 2 else [schnorr, schnorr])
        if valid:
            assert sum(unpack("<II", receipt[:8])) == budget
        else:
            assert receipt == bytes(20)

    # The last byte alone is true. With a one-byte literal, XOR and OR
    # must copy the suffix, while AND must clear it. Alias r0 on reversal.
    program = (bytes.fromhex("00 20 fd0802") + bytes(519) + b"\x80" +
               bytes.fromhex("b1 25 00 11  b2 26 00 11  b3 27 11 00  c1 03"  # XOR, AND, OR, equality
                             " b2 0a 02  b2 08 00 02  b2 09 10 02  52 02"   # NOT, BOOLAND, BOOLOR, VERIFY
                             " b0 29 00  b0 28 00  21 fd0802") +             # BYTEREV, INVERT, constant
               b"\x7f" + b"\xff" * 519 + bytes.fromhex("c0 01"))
    vm.mem_write(DATA+1, program)
    vm.mem_write(items, pack("<6Q", 0, 0, DATA+1, len(program), DATA, 1))
    # Two constants, two full-width comparisons and nine dispatches.
    cost = (len(program) + 7) // 8 + 4 * (1 + 520 // 8) + 9
    for allowance in (cost, cost - 1):
        vm.mem_write(ticks, pack("<I", allowance))
        assert invoke("rs_verify_pooled", *args, len(program), ticks, OUT) == (allowance == cost)
        assert vm.mem_read(OUT, 8) == (pack("<II", cost, 0) if allowance == cost else bytes(8))

    # The first routine writes an empty constant. An unused second body
    # puts MAIN's call on page 64. The kernel receives decoded spans and
    # the host's expiry table. Only a live page zero can supply the callee.
    pages, decoded = stack, stack + 0x1000
    vm.mem_map(pages, 0x22000)
    set_host(pages)
    full = bytes.fromhex("21fdfc01") + bytes(508)
    tail = bytes.fromhex("21fdf501") + bytes(501)
    program = bytes.fromhex("102090ff7f2000") + 255 * full + tail + b"\x5c\x00"
    assert len(program) == 64 * 2048 + 2
    vm.mem_write(decoded, program)
    vm.mem_write(items, pack("<6Q", 0, 0, decoded, len(program), DATA, 1))
    for evicted in (0, 1):
        end = [64] * 65
        end[evicted] = 63
        vm.mem_write(pages, pack("<65H", *end))
        vm.mem_write(pages + 2 * ((4_000_000 + 2047) // 2048), bytes(2))
        vm.mem_write(ticks, pack("<I", 18000))
        assert invoke("rs_verify_pooled", *args, 9000, ticks, OUT) == (evicted != 0)
    print("Linked verifier entries matched marker, Schnorr and page lifetime decisions.")


def check_memory():
    """Run the memory library at its linked addresses with no call hooks."""
    vm = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    vm.mem_map(CODE, 0x2000)
    vm.mem_map(0x40000, 0x1000)
    vm.mem_write(0x40000, memory_image())
    vm.mem_protect(0x40000, 0x1000, UC_PROT_READ | UC_PROT_EXEC)
    vm.mem_map(DATA, 0x1000)
    rng = Random(490)
    initial = rng.randbytes(4096)

    def invoke(entry, dst, src, n, expected, result):
        vm.mem_write(DATA, initial)
        for reg in PRESERVED:
            vm.reg_write(reg, rng.getrandbits(64))
        vm.reg_write(UC_RISCV_REG_RA, RETURN)
        for i, arg in enumerate((dst, src, n)):
            vm.reg_write(UC_RISCV_REG_A0 + i, arg)
        saved = [vm.reg_read(reg) for reg in PRESERVED]
        vm.emu_start(entry, RETURN, count=8*n+12)
        assert vm.reg_read(UC_RISCV_REG_PC) == RETURN
        assert vm.reg_read(UC_RISCV_REG_A0) == result % (1 << 64)
        assert [vm.reg_read(reg) for reg in PRESERVED] == saved
        assert vm.mem_read(DATA, 4096) == expected

    for entry in range(0x40000, 0x40010, 4):
        invoke(entry, 0, 0, 0, initial, 0)
    for n in (1, 2, 17, 520, 2048):
        for start in (0, 1, n, 4096-n):
            for dst, src in ((0, start), (start, 0)):
                moved = bytearray(initial)
                moved[dst:dst+n] = initial[src:src+n]
                invoke(0x40008, DATA+dst, DATA+src, n, moved, DATA+dst)
                if start >= n:
                    invoke(0x40000, DATA+dst, DATA+src, n, moved, DATA+dst)
                diff = next((a-b for a, b in zip(initial[dst:dst+n], initial[src:src+n]) if a != b), 0)
                invoke(0x4000c, DATA+dst, DATA+src, n, initial, diff)
        filled = initial[:4096-n] + b"\x81"*n
        invoke(0x40004, DATA+4096-n, 0x123481, n, filled, DATA+4096-n)
    # Only the last pair differs, across the unsigned 0x7f/0x80 boundary.
    initial = bytes(2047) + b"\x7f" + bytes(2047) + b"\x80"
    invoke(0x4000c, DATA, DATA+2048, 2048, initial, -1)
    invoke(0x4000c, DATA+2048, DATA, 2048, initial, 1)
    print("Linked memory routines matched byte operations and preserved the ABI.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--extensions", action="store_true", help="only run the opt-in verifier")
    if parser.parse_args().extensions:
        check_verifier(extensions=True)
        raise SystemExit
    check_memory()
    check_verifier()
    execute("slot", 20, slots, Random(1923))
    execute("uleb", 54, uleb, Random(128))
    execute("rsByte", 12, rs_byte, Random(12))
    execute("rsTake", 18, rs_take, Random(18))
    execute("rsCompact", 80, rs_compact, Random(80))
    execute("skipLiteral", 17, skip_literal, Random(17))
    execute("skipVector", 56, skip_vector, Random(56), frame=32)
    execute("readPrefix", 81, read_prefix, Random(81))
    execute("z16Size", 101, z16_size, Random(101), frame=48)
    execute("le16", 5, little((1, 0)), Random(16))
    execute("le32", 11, little((1, 3, 2, 0)), Random(32))
    execute("take", 9, take, Random(90))
    execute("smaller", 3, smaller, Random(3))
    execute("resolveOffset", 18, resolve_offset, Random(18))
    execute("zstdField", 10, fields, Random(64))
    execute("floorLog2", 35, floor_log2, Random(35))
    execute("startBits", 42, start_bits, Random(42))
    execute("look", 56, look, Random(56))
    execute("destination", 32, destination, Random(32))
    execute("emitPagedMatch", 100, stale_match, Random(100),
            frame=112, spills=(1, 8, 9, *range(18, 28)))
    check_reservation()
    check_live_match()
    check_crossing_match()
    check_read_literals()
    check_jump_table()
    check_copy_literals()
    check_emit_literals()
    check_loaded_pages()
    execute("advance", 18, advance, Random(18))
    execute("debit", 10, charges(False), Random(10))
    execute("chargeRepeat", 12, charges(True), Random(12))
    check_prices()
