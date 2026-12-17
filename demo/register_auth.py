"""Transaction digest caching and timelock checks for an authenticated register leaf."""

from register_policy import TimelockMode
from script_vm import ScriptFailure, SighashContext, tagged_hash


LOCKTIME_THRESHOLD = 500_000_000
SEQUENCE_FINAL = 0xFFFFFFFF
SEQUENCE_DISABLE = 1 << 31
SEQUENCE_TYPE = 1 << 22
SEQUENCE_MASK = 0xFFFF


class RegisterAuth:
    def __init__(
        self, context: SighashContext, leaf_hash: bytes,
        annex_hash: bytes | None,
    ):
        self.context = context
        self.leaf_hash = leaf_hash
        self.annex_hash = annex_hash
        self._site = 0xFFFFFFFF
        self._digests: dict[int, bytes] = {}

    def select_site(self, position: int) -> None:
        if not 0 <= position <= 0xFFFFFFFF:
            raise ScriptFailure("register signature site exceeds uint32")
        if position != self._site:
            self._site = position
            self._digests.clear()

    def digest(self, hash_type: int) -> bytes:
        # Only the current site's valid hash types need cached final digests.
        if hash_type not in self._digests:
            try:
                message = self.context.sigmsg(hash_type, annex_digest=self.annex_hash)
            except ValueError as error:
                raise ScriptFailure(str(error)) from error
            extension = self.leaf_hash + b"\x00" + self._site.to_bytes(4, "little")
            self._digests[hash_type] = tagged_hash(b"TapSighash", b"\x00" + message + extension)
        return self._digests[hash_type]

    def ancestor_digest(self, control: bytes, depth: int) -> bytes:
        return self.context.ancestor_digest(self.leaf_hash, control, depth, self._site,
                                            annex_digest=self.annex_hash)

    def check_timelock(self, mode: TimelockMode, amount: int) -> bool:
        if self.context.input_sequence is None:
            return False
        sequence = int.from_bytes(self.context.input_sequence, "little")
        lock_time = self.context.lock_time
        if mode == TimelockMode.ABS_HEIGHT:
            return sequence != SEQUENCE_FINAL and 0 <= amount <= lock_time < LOCKTIME_THRESHOLD
        if mode == TimelockMode.ABS_TIME:
            return sequence != SEQUENCE_FINAL and LOCKTIME_THRESHOLD <= amount <= lock_time
        if mode not in (TimelockMode.REL_BLOCKS, TimelockMode.REL_TIME512):
            return False
        return (
            self.context.version >= 2 and not (sequence & SEQUENCE_DISABLE)
            and bool(sequence & SEQUENCE_TYPE) == (mode == TimelockMode.REL_TIME512)
            and 0 <= amount <= (sequence & SEQUENCE_MASK)
        )
