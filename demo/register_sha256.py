"""Reference SHA256STREAM continuation with explicit 40–103 byte states."""

from struct import pack, unpack, unpack_from

from script_vm import ScriptFailure


SHA256_IV = bytes.fromhex(
    "6a09e667 bb67ae85 3c6ef372 a54ff53a 510e527f 9b05688c 1f83d9ab 5be0cd19"
) + bytes(8)

_K = (
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
)
_MASK = 0xffffffff


def _ror(x, n):
    return (x >> n) | ((x << (32 - n)) & _MASK)


def _compress(words, data, offset):
    w = list(unpack_from(">16I", data, offset))
    for i in range(16, 64):
        a, b = w[i - 15], w[i - 2]
        lo = _ror(a, 7) ^ _ror(a, 18) ^ (a >> 3)
        hi = _ror(b, 17) ^ _ror(b, 19) ^ (b >> 10)
        w.append((lo + hi + w[i - 16] + w[i - 7]) & _MASK)

    a, b, c, d, e, f, g, h = words
    for k, x in zip(_K, w):
        s1 = _ror(e, 6) ^ _ror(e, 11) ^ _ror(e, 25)
        s0 = _ror(a, 2) ^ _ror(a, 13) ^ _ror(a, 22)
        t1 = h + s1 + ((e & f) ^ (~e & g)) + k + x
        t2 = s0 + ((a & b) ^ (a & c) ^ (b & c))
        a, b, c, d, e, f, g, h = (t1 + t2) & _MASK, a, b, c, (d + t1) & _MASK, e, f, g
    return tuple((v + x) & _MASK for v, x in zip(words, (a, b, c, d, e, f, g, h)))


def tagged_state(digest):
    words = _compress(unpack(">8I", SHA256_IV[:32]), digest * 2, 0)
    return pack(">8I", *words) + (64).to_bytes(8, "little")


def stream(state, parts, finalize, debit):
    """Charge and compress only complete new blocks, including final padding."""
    count = int.from_bytes(state[32:40], "little")
    if len(state) != 40 + count % 64:
        raise ScriptFailure("malformed SHA256STREAM state")
    size = sum(map(len, parts))
    count += size
    if size > 1024 or count >= 1 << 61:
        raise ScriptFailure("SHA256STREAM size limit")
    data = state[40:] + b"".join(parts)
    if finalize:
        data += b"\x80" + bytes((55 - count) % 64) + (8 * count).to_bytes(8, "big")
    blocks = len(data) // 64
    debit(blocks + (len(parts) + 7) // 8)
    words = unpack(">8I", state[:32])
    for offset in range(0, blocks * 64, 64):
        words = _compress(words, data, offset)
    result = pack(">8I", *words)
    if not finalize:
        result += count.to_bytes(8, "little") + data[blocks * 64:]
    return result, blocks
