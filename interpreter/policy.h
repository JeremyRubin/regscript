#ifndef REGISTER_SCRIPT_POLICY_H
#define REGISTER_SCRIPT_POLICY_H

/* Internal operation tags. packed_control maps effect headers to these
 * tags. Binary operation tags come from the grouped ALU decoder.
 * Only a single unframed scalar JOIN can reach P_MOVE. */
enum {
    P_CONST = 0x00, P_ARG = 0x01, P_EQUAL = 0x02,
    P_ADD = 0x04, P_SUB = 0x05, P_NUMEQUAL = 0x06, P_LT = 0x07,
    P_BOOLAND = 0x08, P_BOOLOR = 0x09, P_NOT = 0x0a, P_SIZE = 0x0b,
    P_ABS_HEIGHT = 0x11, P_REL_BLOCKS = 0x12, P_VERIFY = 0x13, P_MOVE = 0x15,
    P_ABS_TIME = 0x1c,
    P_REL_TIME512 = 0x1d,
    P_LOADCURVE = 0x23, P_BIP340SCHNORRVERIFY = 0x24, P_XOR = 0x25, P_AND = 0x26,
    P_OR = 0x27, P_INVERT = 0x28, P_BYTEREV = 0x29, P_LOAD32 = 0x2a,
    P_LOADCOMPACT = 0x2b, P_PACKCOMPACT = 0x2c, P_UNPACK = 0x2d, P_PACK = 0x2e
};

#endif
