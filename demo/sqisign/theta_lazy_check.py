"""Exercise carries, redundant zeros, and both lazy theta maps on stock RegScript."""

from itertools import product
from random import Random

from field_fast import BANKS, digits, row_routine
from field_mul import PRIME, RADIX, assemble_program
from fips205_spend import make_p2mr_transaction
from register_vm import DEQUE_LEAF_VERSION, execute_register
from theta_lazy import canonicalize, program


def run(code, tx, stream):
    execute_register(code, [stream], tx.control_block, sighash_context=tx.context)


def products(rng):
    code = assemble_program(f"""BUDGET 10000CU; {BANKS} BANK b2 8:1; BANK b3 48:1;
        {row_routine(lazy=True)} {canonicalize().replace("f3", "f1")}
        MAIN {{ CONST r0 0x0000000000000200; PUSH b2 r0;
               READ r0 48; READ r1 48; CALL f0; CALL f1; READ r1 48; VERIFY_EQUAL r0 r1; }}""")
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
    limits = [18*((3 << 49)-1)] + [18*((1 << 55)-1)]*5
    values = [[0]*6, [1]*6, limits, [v // 18 for v in limits],
              [limits[0], 0, 0, 0, 0, limits[-1]]]
    cases = list(product(values, repeat=2))
    cases += [([rng.randint(0, v) for v in limits], [rng.randint(0, v) for v in limits])
              for _ in range(100)]
    inv = pow(RADIX, -1, PRIME)
    for a, b in cases:
        n, m = (sum(d << (55*(5-i)) for i, d in enumerate(q)) for q in (a, b))
        raw = b"".join(x.to_bytes(8, "big") for x in a+b)
        run(code, tx, raw + digits(n*m*inv % PRIME))


def maps(rng):
    def transform(point):
        return [tuple(sum((-1 if (i & j).bit_count() % 2 else 1)*q[k] for j, q in enumerate(point))
                      % PRIME for k in range(2)) for i in range(4)]

    def mul(a, b):
        return (a[0]*b[0] - a[1]*b[1]) % PRIME, (a[0]*b[1] + a[1]*b[0]) % PRIME

    for dual in (False, True):
        code = program(dual)
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        for i in range(12):
            pairs = ([(0, PRIME-1), (PRIME-1, 0)]*4 if i == 0 else [(0, 0)]*8 if i == 1
                     else [(rng.randrange(PRIME), rng.randrange(PRIME)) for _ in range(8)])
            point = transform(pairs[:4]) if dual else pairs[:4]
            squared = transform([mul(q, q) for q in point])
            image = [mul(q, d) for q, d in zip(squared, pairs[4:])]
            run(code, tx, b"".join(digits(x*RADIX % PRIME) for pair in pairs+image for x in pair))


if __name__ == "__main__":
    random = Random(330)
    products(random)
    maps(random)
    print("125 redundant Montgomery products and 24 complete theta point images matched")
