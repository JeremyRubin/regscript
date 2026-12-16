"""Recover a batch of Winternitz chain tips into its public-key hash."""

from dataclasses import dataclass

from operations import array_shift, chain_function, pad_le
from source import Value, number, to_array, type_name


@dataclass
class ChainBatch:
    prefix: Value
    digits: Value
    openings: Value
    count: int
    end: int
    counter: int
    size: int

    def hash_into(self, body, public_key):
        count, size = self.count, self.size
        ty = type_name(size)
        name = f"wots_tips_{count}_{self.end}_{self.counter}_{size}"
        if name not in body.library.functions:
            # The same single-chain primitive serves solitary checksum chains.
            single = chain_function(body.library, self.end, self.counter, size)
            step = name + "_step"
            # GSR carries prefix, unread digits, unread openings, chain index
            # and the growing public-key preimage. Each round consumes one pair.
            script = f"""OP_4 OP_PICK OP_2 OP_PICK {pad_le(1)} OP_CAT
OP_4 OP_PICK OP_1 OP_LEFT OP_4 OP_PICK {number(size)} OP_LEFT @{single} OP_CAT
OP_TOALTSTACK OP_1ADD OP_TOALTSTACK
OP_DUP OP_SIZE OP_NIP {number(size)} OP_SUB OP_RIGHT
OP_SWAP OP_DUP OP_SIZE OP_NIP OP_1SUB OP_RIGHT OP_SWAP
OP_FROMALTSTACK OP_FROMALTSTACK"""
            state = body.library.alias(f"WinternitzState{count}", f"(Ctx8, [u8; {count}], u8, Ctx8)")
            shift = array_shift(body.library, count, "u8")
            body.library.raw(step, script, f"""fn {step}(opening: {ty}, state: {state}) -> {state} {{
    let (address, digits, index, public_key): {state} = state;
    let (digit, rest): (u8, [u8; {count}]) = {shift}(digits, 0);
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_1(address, index);
    let tip: {ty} = {single}(ctx, digit, opening);
    let (_, next): (bool, u8) = jet::increment_8(index);
    (address, rest, next, jet::sha_256_ctx_8_add_{size}(public_key, tip))
}}""")
            tape = type_name(self.openings.width)
            digits = type_name(count)
            text = f"""fn {name}(address: Ctx8, digits: {digits}, openings: {tape}, public_key: Ctx8) -> Ctx8 {{
    let signature: [{ty}; {count}] = <{tape}>::into(openings);
    let (_, _, _, result): {state} = array_fold::<{step}, {count}>(
        signature, (address, {to_array('digits', count)}, 0, public_key)
    );
    result
}}"""
            script = f"OP_0 OP_SWAP\n{count} * [ @{step} ]\nOP_TOALTSTACK OP_2DROP OP_2DROP OP_FROMALTSTACK"
            body.library.raw(name, script, text)
        return body.call(name, [self.prefix, self.digits, self.openings, public_key], "Ctx8")
