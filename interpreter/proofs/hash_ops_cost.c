#include "../hash.c"
#include <assert.h>

extern uint16_t nondet_u16(void);
extern uint8_t nondet_u8(void);
extern bool nondet_bool(void);
extern uint32_t regscript_vector_cost(uint16_t bytes, uint8_t parts);
extern uint32_t regscript_chain_cost(uint16_t pre, uint8_t parts, uint8_t width,
                                   uint8_t size, uint8_t rounds);
extern uint32_t regscript_path_cost(uint16_t parent, uint8_t size, uint8_t depth, uint8_t leaf);

extern uint32_t regscript_path_blocks(uint16_t parent, uint8_t size, uint8_t depth, uint8_t leaf);

int main(void)
{
    uint16_t bytes = nondet_u16();
    uint8_t parts = nondet_u8(), width = nondet_u8(), size = nondet_u8(), rounds = nondet_u8();
    assert(vector_work(bytes, parts) == regscript_vector_cost(bytes, parts));
    assert(chain_work(bytes, parts, width, size, rounds) ==
           regscript_chain_cost(bytes, parts, width, size, rounds));
    bool leaf = nondet_bool();
    if (bytes >= size) {
        uint32_t expected = regscript_path_cost(bytes, size, rounds, leaf);
        size_t logical = path_blocks(bytes, size, rounds, leaf);
        assert(path_work(logical, rounds, leaf) == expected);
        assert(logical == regscript_path_blocks(bytes, size, rounds, leaf));
    }
}
