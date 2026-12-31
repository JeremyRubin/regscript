# Bitcoin Core SHA-256 sources

These files are an unmodified subset of
[Bitcoin Core b391b5ce](https://github.com/bitcoin/bitcoin/tree/b391b5ce5bf1c019654acbb9e1c0074e82cebad2)
under the [upstream license](COPYING). This is the upstream base of the
local P2MR integration at `a72f9c7cd25aa11b3288e7583770a6d4e078c57b`.
The files match that checkout byte for byte.

To reproduce the import from a local Bitcoin Core repository, run the
following from this directory with `BITCOIN` set to the checkout path.

```sh
pin=b391b5ce5bf1c019654acbb9e1c0074e82cebad2
git -C "$BITCOIN" archive "$pin" COPYING src/attributes.h \
    src/compat/byteswap.h src/compat/cpuid.h src/compat/endian.h \
    src/crypto/common.h src/crypto/sha256.h src/crypto/sha256.cpp \
    src/crypto/sha256_sse4.cpp src/crypto/sha256_sse41.cpp \
    src/crypto/sha256_avx2.cpp src/crypto/sha256_x86_shani.cpp \
    src/crypto/sha256_arm_shani.cpp | tar -x
```

When refreshing the pin, compare the file list and per-file flags with
`src/crypto/CMakeLists.txt` and `cmake/introspection.cmake` in that revision.
Keep local adapters and build rules outside this directory.
