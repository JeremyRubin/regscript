"""Pack the selected SHA2-128s witness fields in sequential Script read order."""

from compact_fips205 import key_fields
import compact_fips205_hints as selected
from fips205_reference import FORS_HEIGHT, FORS_TREES, N, WOTS_CHAINS, XMSS_HEIGHT
from hybrid_locals import compile_verifier as compile_stack_verifier
from script_vm import encode_script_num
from witness_stream import pack_pages


def read(size):
    return (size, "WREAD")


def compile_verifier(public_key, *, locals=False):
    return compile_stack_verifier(public_key, use_locals=locals, stream=read)


def compile_split_verifier(public_key):
    return compile_stack_verifier(public_key, use_locals=False, stream=read, stream_auxiliary=False)


def _fors_parts(parts):
    # PATH expects the nearest sibling immediately below the secret.
    # FORS roots are collected on the altstack from tree 13 down to tree 0.
    for tree in reversed(range(FORS_TREES)):
        start = 1 + tree * (1 + FORS_HEIGHT)
        yield from reversed(parts[start:start + 1 + FORS_HEIGHT])


def _layers(parts):
    start = 1 + FORS_TREES * (1 + FORS_HEIGHT)
    while start < len(parts):
        siblings = start + WOTS_CHAINS
        end = siblings + XMSS_HEIGHT
        yield (*reversed(parts[siblings:end]), *parts[start:siblings])
        start = end


def witness_chunks(trace, public_key):
    """Return canonical pages for a verifier that starts with an empty stack."""
    parts = trace.signature_parts
    fields = [*key_fields(public_key), trace.digest, parts[0], public_key[:N],
              trace.keypair_addresses[0], trace.tree_addresses[0], *_fors_parts(parts)]
    for layer, values in enumerate(_layers(parts)):
        fields.extend(values)
        fields.append(trace.checksum_bytes[layer])
        # Script authenticates these successor fields against the current tree.
        tree = int.from_bytes(trace.tree_addresses[layer], "big")
        keypair = tree & ((1 << XMSS_HEIGHT) - 1)
        fields.extend((keypair.to_bytes(4, "big"), (tree >> XMSS_HEIGHT).to_bytes(8, "big")))
    fields.append(public_key[N:])
    return pack_pages(b"".join(fields))


def split_arguments(trace, public_key):
    """Frame the ordinary work-stack items followed by signature-only ROM pages."""
    parts = trace.signature_parts
    stack = selected.initial_stack(trace, public_key)
    auxiliary = tuple(item for name, item in zip(selected.initial_names(), stack)
                      if not name.startswith("sig_"))
    signature = [parts[0], *_fors_parts(parts)]
    for values in _layers(parts):
        signature.extend(values)
    return (encode_script_num(len(auxiliary)), *auxiliary, *pack_pages(b"".join(signature)))
