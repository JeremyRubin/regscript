"""Expand WOTS+ into separate calls of the single-state indexed chain."""
from compact_fips205 import repeat, records
from inline_repeat import Counter


def one_chain_at_a_time(k):
    # Process lane 34 first. Its digit is immediately below the prefix.
    # SHA256V streams BE4(lane) as three zeros and its low byte.
    return records(
        repeat(35, k, "ROLL", k + 35, Counter(), "SUB", "ROLL", "SWAP",
               repeat(k, k + 1, "PICK"), bytes(3), 34, Counter(), "SUB",
               "SIZE", "NOTIF", "DROP", b"\x00", "ENDIF",
               15, 4, 16, k + 2, "SHA256V_CHAIN", "TOALTSTACK"),
        repeat(k, "DROP"), repeat(35, "FROMALTSTACK"))
