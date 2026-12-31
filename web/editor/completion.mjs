import {indexedField, txFields, reductionModes, stringNames, zeroSources, instructionNames,
  operandGrammar, sighashNames, sliceModes, wordFormats} from "./assembly.mjs";
import {maskTypedLiterals} from "./code-buffer.mjs";
import {directives, memoryDeclarations} from "./syntax.mjs";

const descriptions = {
  READ: "Read the next bytes from the witness stream into the destination.",
  HASH: "Hash the segments in order with SHA-256 and keep the requested number of digest bytes.",
  SLICE: "Extract a field by bit or byte position and encode it at the requested output width.",
  JOIN_BITS: "Place the high field above the low field and encode the combined integer.",
  JOIN: "Concatenate the segments, optionally prefixing each with its eight-byte little-endian length.",
  PATH: "Read sibling hashes from the witness and compute the Merkle root of an addressed path.",
  "PATH TAPBRANCH": "Fold the oldest hashes in a u256 bank into a 32-byte node, consuming one entry per level.",
  TXGET: "Read a transaction field. Input and output indices start at zero.",
  LOADPATH: "Replace a u256 bank of at least 128 slots with the selected input’s authenticated sibling hashes.",
  TRIM: "Discard the oldest and newest entries, or use ALL to empty the bank.",
  SHA256STREAM: "Start or continue SHA-256. Save the next state or return 1–32 digest bytes.",
  DIGITS: "Split a bit field into fixed-width digits, returning one byte per digit.",
  REDUCE: "Reduce paired bytes or use a repeated literal byte. Store the result in little-endian order.",
  MULADD: "Write both halves of the unsigned product plus two addends.",
  ACC: "Add both destination words to the unsigned product.",
  VERIFY_EQUAL: "Compare the register’s bytes with the second value and reject if they differ.",
  SIGHASH: "Compute the transaction digest for the selected signature mode.",
  CHAIN: "Run the addressed SHA-256 chain from its starting counter up to the end counter.",
  SPECSTR: "Load a tag digest, the raw SLH-DSA message prefix or a 40-byte SHA-256 starting state.",
  CONST: "Write literal bytes from the program to the destination. Execution fails above 520 bytes.",
  ARG: "Read a CompactSize length and then that many bytes from the witness stream.",
  EQUAL: "Return true if the two byte strings match exactly.",
  ADD: "Add two 64-bit words with wrapping.",
  SUB: "Subtract the second 64-bit word from the first with wrapping.",
  NUMEQUAL: "Return true if the two 64-bit words are equal.",
  LT: "Compare two unsigned 64-bit words, returning true if the first is smaller.",
  LOAD32: "Read four little-endian witness bytes into a 64-bit word.",
  LOADCOMPACT: "Read a canonical Bitcoin CompactSize integer into a 64-bit word.",
  PACKCOMPACT: "Write the canonical CompactSize encoding of the source word.",
  UNPACK: "Decode source bytes into an eight-byte little-endian word.",
  PACK: "Encode a word as a minimal Script number or unsigned integer.",
  BOOLAND: "Return true if both values are true.",
  BOOLOR: "Return true if either value is true.",
  NOT: "Return the opposite of the source’s boolean value.",
  SIZE: "Return the byte length of the source.",
  MOVE: "Copy a value to the destination.",
  MUL: "Multiply two 64-bit words and write the low and high halves to their destinations.",
  BIP340SCHNORRVERIFY: "Require the x-only Schnorr check to match the expected result.",
  XOR: "Combine corresponding bits, setting each result bit when exactly one input bit is set.",
  AND: "Keep each bit that is set in both inputs.",
  OR: "Keep each bit that is set in either input.",
  INVERT: "Flip every bit in the source.",
  BYTEREV: "Reverse the order of the bytes in the source.",
  VERIFY: "Reject the input if the source is false.",
  TIMELOCK: "Require the transaction to meet the selected absolute or relative time constraint.",
  "TIMELOCK ABS_HEIGHT": "Require an absolute transaction lock measured in block height.",
  "TIMELOCK ABS_TIME": "Require an absolute transaction lock measured in Unix time.",
  "TIMELOCK REL_BLOCKS": "Require a relative sequence lock measured in blocks.",
  "TIMELOCK REL_TIME512": "Require a relative sequence lock measured in 512-second units.",
  LOADCURVE: "Select the elliptic curve for subsequent Schnorr checks.",
  REPEAT: "Run once for each index from zero through the last ordinal, inclusive. REPEAT(0..=34) runs 35 times.",
  "UNROLL!": "Expand the body at assembly time. Each copy loads the index as an eight-byte little-endian word unless you choose _.",
  IF: "Take the first branch for any nonzero word.",
  ELSE: "Start the false branch of the enclosing IF.",
  BUDGET: "Set this input’s allowance at four ticks per CU. Any excess above the default adds weight.",
  EMPTY: "Declare memory with no live cells.",
  FILL: 'Start every cell live. Use FILL(0) for fixed-width cells or FILL(z"") for variable-width cells.',
  ROUTINE: "List parameters from r0 in order, then RETURNS with the registers kept by RESTORE.",
  MAIN: "Begin execution after all routine definitions.",
  "CODEBLOCK!": "Name the encoded bytes of a group of statements for PROGRAM slices. The braces emit no bytes.",
  "DEADCODE!": "Assemble the enclosed instructions as a DATA! payload. The current program skips them during scanning and execution.",
  "ASSERT!": "Check the final layout at assembly time. This directive emits no bytes.",
  "DATA!": "Embed bytes in a skipped CONST. The label covers only the payload for PROGRAM slices.",
  BATCH: "Run a nonempty list of CLOBBER calls once in order. An enclosing REPEAT supplies the ordinal.",
  CALL: "Use EXEC for zero parameters or ARGS for literals and cursors. End with CLOBBER or RESTORE.",
  BWRITE: "Replace a live entry with the register value. Age zero selects the newest entry.",
  BREAD: "Copy an entry into a register. Age zero selects the newest entry.",
  WRITE: "Append the register value, evicting the oldest entry if the memory region is full.",
  PUSHFRONT: "Insert the register value at the front. Fail if the region is full.",
  PUSH: "Append the register value. Fail if the memory region is full.",
  POP: "Remove the newest entry from the memory region and write it into the register.",
  POPFRONT: "Remove the oldest entry from the memory region and write it into the register.",
  COUNT: "Write the region’s live entry count into the register as a 64-bit word.",
  "RAW!": "Insert the given bytes directly into the encoded program.",
};

export function instructionHelp(line) {
  const [name, mode] = line.split("#", 1)[0].trim().toUpperCase().split(/[\s,;(){}]+/);
  const key = Object.hasOwn(descriptions, `${name} ${mode}`) ? `${name} ${mode}` : name;
  return Object.hasOwn(descriptions, key) ? descriptions[key] : "";
}

const typedLiterals = ["u64le", "u64be", "ascii"];
const labeledBlocks = ["CODEBLOCK!", "DEADCODE!"];
const mnemonics = [...new Set(instructionNames.map(name => name.split(" ")[0])), ...directives];
const timelocks = instructionNames.filter(name => name.startsWith("TIMELOCK ")).map(name => name.split(" ")[1]);
const registers = Array.from({length: 15}, (_, i) => `r${i}`);
const sources = [...registers, ...Array.from({length: 16}, (_, i) => `b${i}`)];
const labels = {streamMode:"mode", streamState:"state", destination:"dst", expectation:"expected", register:"register", dest:"highDst", src:"src", vector:"[segments…]",
  rhs:"value", node:"node", digestWidth:"digestBytes", immediate:"number", readLength:"byteCount",
  stringId:"id", literal:"value", widths:"counterBytes:digestBytes", hashType:"flag", curve:"domain", sliceMode:"mode",
  pathMode:"mode:depth", count:"count", lastOrdinal:"last ordinal", lockMode:"mode", curveField:"hex",
  wordFormat:"format", bank:"region", age:"age", routine:"routine", routineId:"fN", initializer:"value",
  memoryType:"type", memorySlot:"mN[count]", argument:"argument", label:"name"};
const operandTypes = {
  txField:"transaction field", streamMode:"UPDATE|FINALIZE", streamState:"IV|reg|bank entry", trimFront:"scalar|ALL",
  destination:"reg|push(m0)", dest:"reg|push(m0)", register:"reg", expectation:"0|1|r0–r13",
  src:"scalar", rhs:"scalar|bytes", vector:"scalar|pop", node:"scalar|witness", chainStart:"scalar|rN[i]",
  pad:"keyword", sliceMode:"bits|bytes|bits[i]|bytes[i]", immediate:"u8", digestWidth:"uint",
  readLength:"uint", count:"uint", lastOrdinal:"u8", range:"inclusive range",
  layout:"property", comparison:"operator", expected:"uint",
  index:"reg|_", IN:"keyword", wordRange:"start..end", STEP:"keyword", stride:"uint64",
  bank:"mN", routine:"routine", routineId:"routine", label:"@label",
  age:"uint|reg|indexed age|cursor", initializer:'0|z""', memoryType:"uN|bytesW*", memorySlot:"mN[count]", computeUnits:"CU",
  literal:"bytes", curveField:"hex",
  argument:"bytes|cursor", widths:"width pair", pathMode:"mode:depth",
  hashType:"sighash flag", curve:"curve domain", stringId:"name|uint64",
  wordFormat:"scriptnum|ule|ube", lockMode:"timelock mode",
};
const argumentNames = {
  SLICE: ["unit", "dst", "src", "start", "length", "PAD", "resultBytes"],
  JOIN_BITS: ["dst", "high", "low", "shift", "outBytes"],
  CHAIN: ["dst", "state", "start", "end", "counterBytes:digestBytes", "[prefixSegments…]"],
  "PATH TAPBRANCH": ["dst", "node", "bank", "count"],
  TXGET: ["dst", "field", "[index]"],
  TRIM: ["bank", "front", "back"],
  LOADPATH: ["bank", "index"],
  PATH: ["dst", "prefix", "index", "mode:depth", "counterBytes:digestBytes", "node"],
  DIGITS: ["dst", "src", "bitOffset", "bitWidth", "count"],
  REDUCE: ["mode", "dst", "lhs", "rhs", "outBytes"],
  "DATA!": ["name", "payload"],
  "UNROLL!": ["index", "IN", "range", "STEP", "step"],
  MULADD: ["lowDst", "highDst", "a", "b", "c", "d"],
  ACC: ["lo", "hi", "a", "b"],
  MUL: ["lowDst", "highDst", "a", "b"],
  BIP340SCHNORRVERIFY: ["expected", "publicKey", "signature", "message"],
};
const controlGrammar = {
  SLICE:["sliceMode","destination","src","immediate","immediate","pad","immediate"], "DATA!":["label","literal"],
  "ASSERT!":["layout","comparison","expected"],
  REPEAT:["range"], "UNROLL!":["index","IN","wordRange","STEP","stride"],
  IF:["src"], ELSE:[], "RAW!":["literal"], TIMELOCK:["lockMode"],
};

function grammar(name) {
  if (labeledBlocks.includes(name)) return ["label"];
  return Object.hasOwn(controlGrammar, name) ? controlGrammar[name] :
    operandGrammar(name).flatMap(field => field === "slice" ? ["sliceMode", "src"] : [field]);
}
function signature(name) {
  if (name === "SLICE") return "SLICE unit dst src start length [PAD resultBytes]";
  if (name === "BUDGET") return "BUDGET amountCU;";
  if (name === "BATCH") return "BATCH { CALL fN ... CLOBBER; ... }";
  if (name === "CALL") return "CALL fN (EXEC | ARGS ...) (CLOBBER | RESTORE);";
  if (name === "REPEAT") return "REPEAT(0..=N) { ... }";
  if (name === "UNROLL!") return "UNROLL! (reg | _) IN start..end [STEP n] { ... }";
  if (name === "EMPTY") return "EMPTY type mN[count] [CURSORS(cN, …)];";
  if (name === "FILL") return "FILL(value) type mN[count] [CURSORS(cN, …)];";
  if (name === "ROUTINE") return "ROUTINE fN(r0, …) RETURNS (rN, …) { ... }";
  if (labeledBlocks.includes(name)) return name + " @name { ... }";
  if (name === "ASSERT!") return "ASSERT! property comparison expected;";
  if (name === "DATA!") return "DATA! @name bytes;";
  if (name === "MAIN" || name === "ELSE") return name + " { ... }";
  if (name === "TRIM") return "TRIM bank (ALL | front back)";
  if (name === "JOIN") return "JOIN dst [FRAMED] [segments…]";
  if (name === "SHA256STREAM") return "SHA256STREAM mode dst [digestBytes] state [FRAMED] [segments…]";
  if (name === "TIMELOCK") return "TIMELOCK mode amount";
  if (name.startsWith("TIMELOCK ")) return name + " amount";
  const fields = argumentNames[name] ?? grammar(name).map(field => labels[field]);
  return [name, ...fields].join(" ");
}

function argumentOptions(field, insideLoop, prefix, room, banks, routines, bankSources) {
  if (!banks && field !== "memorySlot") banks = 1;
  const scalar = [...sources, ...zeroSources];
  if (insideLoop) scalar.push("i");
  if (bankSources && /^m/i.test(prefix)) {
    for (let id = 0; id < Math.min(banks, 8); ++id) {
      const ages = insideLoop ? [0, 1, 2, 3, 4, 5, "i", "oldest+i"] : [0, 1, 2, 3, 4, 5];
      for (const age of ages) scalar.push(`m${id}[${age}]`);
    }
  }
  switch (field) {
    case "reduction": return reductionModes;
    case "reductionSource": return [...scalar, "0", "255"];
    case "stringId": return stringNames;
    case "txField": return txFields;
    case "streamMode": return ["UPDATE", "FINALIZE"];
    case "streamState": return ["IV", ...registers, ...scalar.filter(word => word.startsWith("m"))];
    case "trimFront": return ["ALL", ...scalar];
    case "bank": return Array.from({length:banks}, (_, i) => `m${i}`);
    case "routine": return Array.from({length:routines}, (_, i) => `f${i}`);
    case "age": return ["0", ...registers, ...(insideLoop ? ["i", "i+1", "1-i", "2i"] : [])];
    case "initializer": return ["(0)", '(z"")'];
    case "memoryType": return ["u8", "u16", "u32", "u64", "u256", "bytes1*", "bytes32*"];
    case "memorySlot": return [`m${banks}[1]`];
    case "routineId": return [`f${routines}`];
    case "range": return ["(0..=0)", "(0..=1)", "(0..=34)", "(0..=255)"];
    case "comparison": return ["==", "!=", "<=", ">=", "<", ">"];
    case "index": return [...registers, "_"];
    case "IN": case "STEP": return [field];
    case "wordRange": return ["0..4", "0..16"];
    case "stride": return ["1", "2", "4"];
    case "computeUnits": return /^\d+$/.test(prefix) ? [prefix + "CU"] : ["763CU"];
    case "expectation": return ["1", "0", ...registers.slice(0, 14)];
    case "register": return registers;
    case "dest": case "destination": return [...registers, ...(banks ? ["push(m0)"] : [])];
    case "src": return scalar;
    case "rhs": return [...scalar, ...typedLiterals];
    case "argument": case "literal": return [...typedLiterals];
    case "vector": {
      const pop = "pop(m0):";
      const groups = !banks ? [] : prefix.toLowerCase().startsWith(pop)
        ? Array.from({length:room}, (_, i) => pop + (i+1)) : [pop + "1"];
      return room > 0 ? [...scalar, ...groups] : [];
    }
    case "node": return [...scalar, "witness"];
    case "chainStart": return insideLoop ? [...scalar, ...registers.map(reg => reg + "[i]")] : scalar;
    case "digestWidth": return ["32", "16"];
    case "readLength": return ["1", "16", "32", "64"];
    case "count": return ["2", "16", "35"];
    case "lastOrdinal": return ["0", "1", "255"];
    case "widths": return ["1:16", "4:16", "1:32", "4:32"];
    case "pathMode": return ["leaf:1", "node:1"];
    case "lockMode": return timelocks;
    case "curve": return ["secp256k1", "P-521", "EXPLICIT"];
    case "hashType": {
      const types = [...sighashNames, ...registers];
      return [...types, ...types.map(type => type + "|CODEPOSITION")];
    }
    case "pad": return ["PAD"];
    case "sliceMode": return sliceModes.filter(mode => insideLoop || !mode.endsWith("[i]"));
    case "wordFormat": return wordFormats;
    default: return [];
  }
}

function operandHelp(field, name, arg) {
  switch (field) {
    case "dest": case "destination": return "Choose r0–r14 to store the result, or push(m0) to append it to memory.";
    case "expectation": return "Require a valid (1) or invalid (0) signature, or read the expected word from r0–r13.";
    case "register": return "Choose a named register from r0 through r14.";
    case "argument": return "Use a byte literal or a cursor. c0 keeps its age. c0=0, c0+=1 and c0-=1 update it before reading.";
    case "bank": return "Choose a declared memory region by its zero-based ID.";
    case "age": return "Use a number, register, indexed age or cursor declared on this region. Cursor assignments take effect before access.";
    case "routine": return "Choose a declared routine by its zero-based ID.";
    case "label": return "Use a unique case-sensitive label such as @body.";
    case "computeUnits": return "Use 0CU through 4000000CU. Each CU contributes four transaction ticks.";
    case "initializer": return descriptions.FILL;
    case "memoryType": return "Use uN for a fixed width in bits or bytesW* for a maximum width in bytes.";
    case "memorySlot": return "Name the next memory region and give its positive capacity, such as m0[3].";
    case "rhs": return "Choose a scalar source or supply bytes with 0x, u64le(n), u64be(n) or ascii(\"text\").";
    case "txField": return "Choose a transaction field. Amounts, indices, counts and sequence numbers use wire byte order.";
    case "streamMode": return "UPDATE saves the next state. FINALIZE returns the requested number of digest bytes.";
    case "streamState": return "Use IV to start fresh or supply a saved 40–103 byte state.";
    case "trimFront": return "Discard this many oldest entries, or choose ALL to empty the bank.";
    case "src": return "Use a register, a byte constant (b0–b15), or a zero vector.";
    case "vector": return "Add sources in order. Use a pop group to consume a suffix in oldest-first order.";
    case "node": return name === "CHAIN" ? "Use a scalar or witness to read one digest from the stream." :
      "Choose a scalar source or witness to read the node from the stream.";
    case "chainStart": return "Use a scalar start index or rN[i] for one byte at the current loop ordinal.";
    case "digestWidth": return "Enter the number of SHA-256 digest bytes to keep, from 1 to 32.";
    case "readLength": return "Enter a byte count from 1 to 255.";
    case "count": return "Enter a digit count.";
    case "range": return "Use (0..=N), with both ends included and N from 0 through 255.";
    case "layout": return "Check PROGRAM.length or PROGRAM.pages, or a label’s start, exclusive end, length or pages touched.";
    case "comparison": return "Compare the final layout with a fixed integer.";
    case "expected": return "Enter a nonnegative decimal or hexadecimal integer up to 9007199254740991.";
    case "index": return "Choose r0–r14 to load before each copy or _ to emit just the body.";
    case "IN": case "wordRange": return "Use IN start..end. The end is excluded, so 0..4 gives 0, 1, 2 and 3.";
    case "STEP": case "stride": return "STEP defaults to 1. Use a positive step, such as 0..12 STEP 3 for 0, 3, 6 and 9.";
    case "lastOrdinal": return "Enter the last zero-based loop ordinal (0–255).";
    case "widths": return "Use counterBytes:digestBytes, with widths of 1–8 and 1–32.";
    case "pathMode": return "Use leaf:depth or node:depth with a depth from 0 to 127.";
    case "lockMode": return descriptions.TIMELOCK;
    case "curve": return "Choose a registered curve or supply an explicit domain.";
    case "hashType": return "Choose a hash type or a one-byte register. Append |CODEPOSITION to commit to this header offset.";
    case "sliceMode": return "Choose bits or bytes. Indexed modes advance with the loop index.";
    case "wordFormat": return "Choose a minimal signed Script number, unsigned little-endian, or unsigned big-endian.";
    case "literal": return name === "DATA!" ?
      "Use 0x for an empty payload, hex pairs, u64le(n), u64be(n) or ascii(\"text\"). Read larger payloads in PROGRAM slices of up to 520 bytes." :
      "Use 0x followed by hex pairs, u64le(n), u64be(n) or ascii(\"text\").";
    case "curveField": return "Type this domain field as big-endian hex with the same width as the other fields.";
    case "immediate": return `Enter ${argumentNames[name]?.[arg] ?? "the immediate operand"} as a decimal or hexadecimal number.`;
    default: return "";
  }
}

function valueHelp(word, field) {
  if (word === "TAPBRANCH") return descriptions["PATH TAPBRANCH"];
  if (/^r\d+\[i\]$/.test(word)) return "One byte at the current loop ordinal";
  if (word === "IV") return "Start with the initial SHA-256 state";
  if (word === "FRAMED") return "Prefix each segment with its eight-byte little-endian length";
  if (field === "txField") {
    if (word === "SPENDING_TOTAL") return "Sum of all spent output amounts in satoshis";
    if (word === "TX_FEE") return "Spending total minus all new output amounts in satoshis";
    return indexedField(txFields.indexOf(word)) ? "Requires a zero-based index" : "No index";
  }
  if (field === "lockMode") return descriptions["TIMELOCK " + word];
  if (field === "bank") return "Memory region " + word.slice(1);
  if (field === "routine" || field === "routineId") return "Routine " + word.slice(1);
  if (/^r\d+$/.test(word)) return "Named register " + word.slice(1);
  if (/^b\d+$/.test(word)) return "One byte with value " + word.slice(1);
  if (/^z\d+$/.test(word)) return word.slice(1) + " zero bytes";
  if (word === "u64le") return "Eight-byte unsigned little-endian word";
  if (word === "u64be") return "Eight-byte unsigned big-endian word";
  if (word === "ascii") return "Quoted printable ASCII text";
  if (word === "_") return "Omit the index load";
  if (word === "push(m0)") return "Append to memory region m0";
  if (word === "i") return "Index of the innermost loop, starting at zero";
  if (word.startsWith("pop(m0):")) return "Consume " + word.slice(8) + " newest entries from m0";
  if (word === "EXPLICIT") return "Six curve fields; unavailable in the browser host";
  return "";
}

function programLabels(text, suffixes) {
  // Forward references can name a code block or a literal in a later body.
  const names = new Set();
  const code = maskTypedLiterals(text).replace(/#[^\r\n]*/g, "");
  for (const match of code.matchAll(/\b(?:CODEBLOCK!|DEADCODE!|DATA!|AS)[\s,]+(@[a-z]\w*)/gi))
    names.add(match[1]);
  return [...names].flatMap(name => suffixes.map(suffix => name + suffix));
}

// Positions are UTF-16 indices, matching selectionStart and setRangeText.
export function completionAt(text, caret) {
  const input = maskTypedLiterals(text.slice(0, caret));
  if (/#[^\r\n]*$/.test(input) || text[caret] === "#") return null;
  const clean = input.replace(/#[^\r\n]*/g, comment => " ".repeat(comment.length));
  const frames = [], cursorBanks = [], arities = [];
  let at = 0, banks = 0, main = false, budget = false, raw = false, closed = "";
  for (const match of clean.matchAll(/[{};]/g)) {
    const statement = clean.slice(at, match.index).trimStart();
    const op = statement.match(/^\w+!?/)?.[0].toUpperCase();
    if (op === "ROUTINE") {
      const params = /^ROUTINE\s+f\d+\s*\(([^)]*)\)/i.exec(statement);
      arities.push(params?.[1].match(/\br\d+\b/gi)?.length ?? 0);
    }
    at = match.index + 1;
    if (op === "ASSERT!" && match[0] === ";") continue;
    closed = "";
    if (match[0] === "}") closed = frames.pop();
    else if (match[0] === "{") {
      frames.push(op);
      if (op === "MAIN") main = true;
    } else if (!frames.length) {
      if (memoryDeclarations.includes(op)) {
        for (const id of statement.matchAll(/\bc\d+\b/gi))
          if (id[0].toLowerCase() === "c" + cursorBanks.length) cursorBanks.push("m" + banks);
        banks++;
      }
      if (op === "BUDGET") budget = true;
      if (op === "RAW!") raw = true;
    }
  }
  const routines = arities.length;
  const before = clean.slice(at);
  const range = /^\s*REPEAT\s*(\([^,)]*\)?)$/i.exec(before);
  const prefix = range ? range[1] : before.match(/[^\s,]*$/)[0];
  const start = caret - prefix.length;
  const end = caret + text.slice(caret).match(/^[^\s,#;{}(]*/)[0].length;
  const words = clean.slice(at, start).trim().replace(/^FILL\s*\(\s*(0|z"")\s*\)/i, "FILL $1")
    .split(/[\s,]+/).filter(Boolean);
  const inRoutine = frames.includes("ROUTINE");
  const inBatch = frames.at(-1) === "BATCH";
  const targets = routines - Number(inRoutine);
  function available(name) {
    if (name === "ELSE") return closed === "IF";
    if (name === "ASSERT!") return !inBatch;
    if (raw) return false;
    if (!frames.length) {
      if (main) return false;
      if (name === "BUDGET" || name === "RAW!") return !budget && !banks && !routines;
      if (memoryDeclarations.includes(name)) return !routines && banks < 64;
      return name === "MAIN" || (name === "ROUTINE" && routines < 255);
    }
    if (inBatch) return name === "CALL" && targets > 0;
    if ((name === "DATA!" || labeledBlocks.includes(name)) && frames.includes("UNROLL!")) return false;
    if (name === "CALL" || name === "BATCH") return targets > 0;
    return !memoryDeclarations.includes(name) && !["BUDGET", "MAIN", "ROUTINE"].includes(name);
  }
  const choices = (values, describe) => values
    .filter(word => word.startsWith("@") ? word.startsWith(prefix) : word.toUpperCase().startsWith(prefix.toUpperCase()))
    .map(word => ({word, detail:describe(word)}));
  const fill = /^\s*FILL\s*\(\s*([^()\s]*)$/i.exec(before);
  if (fill && available("FILL")) {
    const options = ["0", 'z""'].filter(word => word.startsWith(fill[1].toLowerCase()));
    return {start:caret - fill[1].length, end:caret + text.slice(caret).match(/^[^\s)#;{}]*/)[0].length,
      signature:signature("FILL"), typeHint:'value:0|z""', hint:descriptions.FILL,
      options:options.map(word => ({word, detail:word === "0" ? "Zero-filled fixed-width cell" : "Empty byte string"}))};
  }
  const declaration = /^\s*ROUTINE\s+f\d+\s*\(([^)]*)\)(.*)$/i.exec(before);
  const registerList = /^\s*ROUTINE\s+f\d+\s*(?:\([^)]*\)\s+RETURNS\s*)?\(((?:\s*r\d+\s*,)*)\s*(r\d*)?$/i.exec(before);
  if (registerList && available("ROUTINE")) {
    const part = registerList[2] ?? "";
    const last = registerList[1].match(/\d+/g)?.at(-1);
    const first = last === undefined ? 0 : Number(last) + 1;
    const values = registers.slice(first, declaration ? undefined : first + 1);
    return {start:caret - part.length, end:caret + text.slice(caret).match(/^\w*/)[0].length,
      signature:signature("ROUTINE"), hint:descriptions.ROUTINE, typeHint:"register:r0–r14",
      options:values.filter(word => word.startsWith(part.toLowerCase())).map(word => ({word}))};
  }
  if (declaration && available("ROUTINE") && /^\s+\w*$/.test(declaration[2]))
    return {start, end, signature:signature("ROUTINE"), hint:descriptions.ROUTINE,
      options:choices(["RETURNS"], () => "Declare which results survive RESTORE.")};
  const alias = declaration && /^\s+RETURNS\s*\([^)]*\)\s*=\s*(\w*)$/i.exec(declaration[2]);
  if (alias && routines && available("ROUTINE")) {
    const target = `f${routines - 1}`;
    return {start:caret - alias[1].length, end, signature:"ROUTINE fN(...) RETURNS (...) = previous;",
      hint:"Reuse the preceding routine body.", options:target.startsWith(alias[1].toLowerCase()) ?
        [{word:target, detail:"Previous routine"}] : []};
  }
  const memory = words[0]?.toUpperCase();
  if (memoryDeclarations.includes(memory) && available(memory)) {
    const list = /\]\s+CURSORS\s*\(((?:\s*c\d+\s*,)*)\s*(c\d*)?$/i.exec(before);
    if (list || /\]\s+\w*$/.test(before)) {
      const id = cursorBanks.length + (list?.[1].match(/,/g) ?? []).length;
      const word = list ? "c" + id : `CURSORS(c${id})`;
      const part = list ? list[2] ?? "" : prefix;
      return {start:caret - part.length, end:caret + text.slice(caret).match(/^\w*/)[0].length,
        signature:signature(memory), typeHint:"cursor:c0–c254",
        hint:"Declare consecutive cursors for this region. Each starts at age zero and keeps its age across calls and loops.",
        options:id < 255 && word.toUpperCase().startsWith(part.toUpperCase()) ? [{word}] : []};
    }
  }
  if (!words.length) {
    const allowed = mnemonics.filter(available);
    return {start, end, signature:"Statement", hint:"A trailing ! marks an assembler directive.",
      options:choices(allowed, instructionHelp)};
  }
  let name = words[0].toUpperCase();
  if (!mnemonics.includes(name) || !available(name)) return null;
  let arg = words.length - 1;
  if (arg > 0 && (name === "TIMELOCK" || (name === "PATH" && words[1].toUpperCase() === "TAPBRANCH"))) {
    name += " " + words[1].toUpperCase();
    if (!instructionNames.includes(name)) return null;
    arg--;
  }
  let fields = grammar(name);
  let form = signature(name);
  if (name === "TRIM" && words[2]?.toUpperCase() === "ALL") return null;
  if (name === "SHA256STREAM" && arg > 0) {
    const mode = words[1].toUpperCase();
    if (mode !== "UPDATE" && mode !== "FINALIZE") return null;
    if (mode === "FINALIZE") fields.splice(2, 0, "digestWidth");
    form = mode === "FINALIZE" ? "SHA256STREAM FINALIZE dst digestBytes state [FRAMED] [segments…]" :
      "SHA256STREAM UPDATE dst state [FRAMED] [segments…]";
  }
  if (name === "TXGET" && arg >= 2 && indexedField(txFields.indexOf(words[2].toUpperCase()))) fields.push("src");
  if (name === "CALL" && arg > 0) {
    const id = /^f(\d+)$/i.exec(words[1]);
    if (!id || Number(id[1]) >= targets) return null;
    const arity = arities[Number(id[1])];
    const entry = arity ? "ARGS" : "EXEC";
    const modes = inRoutine || inBatch ? ["CLOBBER"] : ["CLOBBER", "RESTORE"];
    form = ["CALL", words[1], entry, ...Array(arity).fill("bytes|cursor"), modes.join("|")].join(" ") + ";";
    if (arg === 1) return {start, end, signature:form, hint:descriptions.CALL,
      options:choices([entry], () => arity ? "Supply " + arity + " arguments." : "Enter with the current registers.")};
    if (words[2].toUpperCase() !== entry || arg > arity + 2) return null;
    if (arg === arity + 2) return {start, end, signature:form, hint:descriptions.CALL,
      options:choices(modes, mode => mode === "CLOBBER" ? "Keep all writes." : "Keep only the declared results.")};
    fields = ["routine", "arguments", ...Array(arity).fill("argument")];
  }
  if (name === "LOADCURVE" && words[1]?.toUpperCase() === "EXPLICIT") {
    fields = ["curve", ...Array(6).fill("curveField")];
    form = "LOADCURVE EXPLICIT p a b Gx Gy n";
  }
  const byteSlice = name === "SLICE" && /^bytes(?:\[i\])?$/i.test(words[1]);
  if (byteSlice && words[3]?.toUpperCase() === "PROGRAM") {
    if (arg > 4 || (arg === 4 && words[4].endsWith("]"))) return null;
    const suffixes = prefix.includes(".") ? [".start", ".end", ".length"] : arg === 3 ? [""] : [".length"];
    const values = programLabels(text, suffixes);
    return {start, end, signature:"SLICE bytes dst PROGRAM @name | @name[lo..hi] | start length",
      typeHint:arg === 3 ? "start:offset|@label" : "length:1–520",
      hint:arg === 3 ? "Read a whole label, a byte range ending before hi, or an offset and length." :
        "Read 1–520 bytes. Use @name.length for the size of a labeled span.",
      options:values.filter(word => word.startsWith(prefix)).map(word => ({word}))};
  }
  if (name === "SLICE" && arg === 6 && words[6]?.toUpperCase() !== "PAD") return null;
  const field = fields[arg] ?? (fields.at(-1) === "vector" ? "vector" : undefined);
  if (!field) return null;
  let room = name === "CHAIN" ? 62 : 64;
  const framing = name === "JOIN" || name === "SHA256STREAM";
  if (field === "vector") {
    const segments = words.slice(1 + fields.indexOf("vector"));
    if (framing && segments[0]?.toUpperCase() === "FRAMED") segments.shift();
    for (const segment of segments) {
      const pop = /^pop(?:\(m0\))?:(\d+)$/i.exec(segment);
      room -= pop ? Number(pop[1]) : 1;
    }
  }
  let options = argumentOptions(field, inRoutine || frames.includes("REPEAT"), prefix, room, banks, name === "CALL" ? targets : routines, name !== "SLICE");
  if (field === "layout")
    options = ["PROGRAM.length", "PROGRAM.pages", ...programLabels(text, [".start", ".end", ".length", ".pages"])];
  if (field === "age" || field === "argument") {
    const bank = words.at(-1).replace(/^long:/i, "").toLowerCase();
    const update = /^c\d+[+=-]/i.test(prefix);
    for (const [id, region] of cursorBanks.entries()) {
      if (field === "age" && bank !== region) continue;
      if (update) options.push(`c${id}=0`, `c${id}+=1`, `c${id}-=1`);
      else options.push("c" + id);
    }
  }
  if (framing && arg === fields.indexOf("vector")) options.push("FRAMED");
  if (name === "PATH" && arg === 0) options.push("TAPBRANCH");
  if (byteSlice && field === "src") options = [...options, "PROGRAM"];
  if (name === "FILL" && field === "memoryType") {
    const type = words[1] === "0" ? "u" : "bytes";
    options = options.filter(option => option.startsWith(type));
  }
  const label = argumentNames[name]?.[arg] ?? labels[field] ?? field;
  return {start,end,signature:form, typeHint:label + ":" + operandTypes[field], hint:operandHelp(field, name, arg), options:choices(options, word => valueHelp(word, field))};
}

// Inline placeholders are editable source. A skipped operand stays visibly incomplete.
export function instructionTemplate(name) {
  if (name === "TIMELOCK") return "TIMELOCK ‹mode:timelock mode› ‹amount:scalar›;";
  if (name === "TRIM") return "TRIM ‹bank:mN› ‹ALL or front back›;";
  if (name === "SHA256STREAM") return "SHA256STREAM ‹mode:UPDATE|FINALIZE› ‹dst:reg|push(m0)› ‹state or digestBytes state› ‹[segments…]:scalar|pop›;";
  if (name === "PAD") return "PAD ‹resultBytes:u8›";
  if (name === "BATCH") return "BATCH { }";
  if (name === "ROUTINE") return "ROUTINE ‹fN:routine›() RETURNS () { }";
  if (name === "CALL") return "CALL ‹routine:fN› ‹entry:EXEC|ARGS …› ‹mode:CLOBBER|RESTORE›;";
  if (name === "REPEAT") return "REPEAT(0..=‹last:u8›) { }";
  if (name === "UNROLL!") return "UNROLL! ‹index:reg|_› IN 0..‹end:uint64› { }";
  const fields = name === "SLICE" ? grammar(name).slice(0, 5) : grammar(name);
  const holes = fields.map((field, i) => {
    const label = argumentNames[name]?.[i] ?? labels[field] ?? (field === "computeUnits" ? "amount" : field);
    return `‹${label}:${operandTypes[field] ?? field}›`;
  });
  if (name === "FILL") return `FILL(${holes[0]}) ${holes.slice(1).join(" ")};`;
  const block = ["IF", "ELSE", "ROUTINE", "MAIN", "BATCH", ...labeledBlocks].includes(name);
  return [name, ...holes].join(" ") + (block ? " { }" : ";");
}

export function nextHole(text, start) {
  const rest = text.slice(start);
  const boundary = rest.search(/[;{}#]/);
  const match = /‹[^‹›]*›/.exec(boundary < 0 ? rest : rest.slice(0, boundary));
  if (!match) return null;
  const from = start + match.index;
  return [from, from + match[0].length];
}

// Only consume Tab when there is an open, selectable suggestion.
export function insertionKey(event, optionCount, explicitSelection) {
  if (!optionCount || event.isComposing || event.shiftKey || event.ctrlKey || event.altKey || event.metaKey) return false;
  return event.key === "Tab" || (event.key === "Enter" && explicitSelection);
}

export function attachCompletion(source, trigger, panel) {
  const title = document.createElement("code"), hint = document.createElement("p");
  const form = document.createElement("p"), list = document.createElement("ul");
  const keys = document.createElement("small");
  const typeHint = document.createElement("span");
  typeHint.className = "operand-type";
  form.append(title, typeHint);
  keys.textContent = "↑ ↓ choose · Tab inserts or advances · Esc closes";
  keys.className = "completion-keys";
  hint.id = panel.id + "-hint";
  list.id = panel.id + "-list";
  list.setAttribute("role", "listbox");
  list.setAttribute("aria-label", "Assembly suggestions");
  panel.classList.add("assembly-completion");
  panel.replaceChildren(form, hint, list, keys);
  trigger.setAttribute("aria-controls", panel.id);
  source.setAttribute("aria-autocomplete", "list");
  source.setAttribute("aria-controls", list.id);
  const descriptions = [source.getAttribute("aria-describedby"), hint.id].filter(Boolean).join(" ");
  source.setAttribute("aria-describedby", descriptions);

  let editingHoles = false;
  let model = null, selected = 0, chooseWithEnter = false;
  function close() {
    model = null;
    panel.hidden = true;
    trigger.setAttribute("aria-expanded", "false");
    source.removeAttribute("aria-activedescendant");
    hint.textContent = "";
  }
  function activate(index, scroll) {
    if (!model?.options.length) return;
    list.children[selected]?.setAttribute("aria-selected", "false");
    selected = index;
    const row = list.children[selected];
    row.setAttribute("aria-selected", "true");
    source.setAttribute("aria-activedescendant", row.id);
    if (model.signature === "Statement") title.textContent = signature(model.options[selected].word);
    if (scroll) {
      const top = row.offsetTop;
      if (top < list.scrollTop) list.scrollTop = top;
      else if (top + row.offsetHeight > list.scrollTop + list.clientHeight)
        list.scrollTop = top + row.offsetHeight - list.clientHeight;
    }
  }
  function show(explicit = false) {
    if (source.disabled) { close(); return; }
    chooseWithEnter = explicit;
    model = source.selectionStart === source.selectionEnd ? completionAt(source.value, source.selectionStart) : null;
    if (!model && explicit) {
      model = {signature:"Assembly help", options:[], hint:"Place the caret on a mnemonic, an operand, or a new line to request suggestions."};
    }
    // After a complete statement, wait for a prefix or an explicit request.
    // Otherwise closing the panel on blur can move Run out from under a click.
    if (!model || (!explicit && model.signature === "Statement" &&
        (!model.options.length || model.start === source.selectionStart))) { close(); return; }
    const rows = model.options.map(({word, detail}, i) => {
      const li = document.createElement("li"), code = document.createElement("code");
      li.id = list.id + "-" + i;
      li.setAttribute("role", "option");
      li.setAttribute("aria-selected", "false");
      code.textContent = word; li.append(code);
      if (detail) { const label = document.createElement("span"); label.textContent = detail; li.append(label); }
      return li;
    });
    list.replaceChildren(...rows);
    list.scrollTop = 0;
    list.hidden = keys.hidden = rows.length === 0;
    typeHint.textContent = model.typeHint ?? "";
    title.textContent = model.signature;
    hint.textContent = !rows.length && model.signature === "Statement" ? "No matching statement." : model.hint;
    panel.hidden = false;
    trigger.setAttribute("aria-expanded", "true");
    selected = 0;
    source.removeAttribute("aria-activedescendant");
    activate(0, false);
  }
  function insert() {
    const chosen = model?.options[selected];
    if (!chosen) return;
    const {start, end} = model;
    const next = source.value[end] ?? "";
    const tail = source.value.slice(end);
    const following = /^\s*\n\s*(\w+!?)/.exec(tail);
    const beforeInstruction = following && mnemonics.includes(following[1].toUpperCase());
    if ((model.signature === "Statement" || chosen.word === "PAD") &&
        (/^\s*(?:$|[;}#])/.test(tail) || beforeInstruction)) {
      const template = instructionTemplate(chosen.word);
      const semicolon = template.endsWith(";") && tail.match(/^[ \t]*;/);
      source.setRangeText(template, start, end + (semicolon ? semicolon[0].length : 0), "end");
      source.focus({preventScroll:true});
      source.dispatchEvent(new Event("input", {bubbles:true}));
      const hole = nextHole(source.value, start);
      editingHoles = !!hole;
      if (hole) source.setSelectionRange(...hole);
      else if (template.endsWith("{ }")) source.setSelectionRange(start + template.length - 1, start + template.length - 1);
      close();
      return;
    }
    const needsSpace = !next || !/[\s,#;{}()]/.test(next);
    const suffix = next === "(" ? "" : chosen.word === "ascii" ? '("")' : typedLiterals.includes(chosen.word) ? "()" : "";
    const word = chosen.word + suffix + (needsSpace ? " " : "");
    source.setRangeText(word, start, end, "end");
    if (suffix) {
      const inside = start + chosen.word.length + suffix.length / 2;
      source.setSelectionRange(inside, inside);
    } else if (!needsSpace && /[ \t,]/.test(next)) source.setSelectionRange(start + word.length + 1, start + word.length + 1);
    source.focus({preventScroll:true});
    source.dispatchEvent(new Event("input", {bubbles:true}));
    close();
  }

  source.addEventListener("input", event => {
    if (event.isComposing) { close(); return; }
    if (!source.value.slice(source.value.lastIndexOf("\n", source.selectionStart - 1) + 1, source.selectionStart).trim()) {
      close(); return;
    }
    show();
  });
  source.addEventListener("keydown", event => {
    if (event.isComposing) return;
    if (event.ctrlKey && event.code === "Space") { event.preventDefault(); show(true); return; }
    if (event.key === "Escape") editingHoles = false;
    if (editingHoles && event.key === "Tab" && !event.shiftKey && !event.ctrlKey && !event.altKey && !event.metaKey) {
      event.preventDefault();
      const start = source.selectionStart, end = source.selectionEnd;
      const selected = source.value.slice(start, end);
      // Skipping the index must not silently select the valid _ operand.
      if (/^‹[^‹›]*›$/.test(selected) && !selected.endsWith("|_›")) {
        source.setRangeText("_", start, end, "end");
        source.dispatchEvent(new Event("input", {bubbles:true}));
      }
      const at = source.selectionEnd;
      const hole = nextHole(source.value, at);
      if (hole) source.setSelectionRange(...hole);
      else {
        editingHoles = false;
        const finish = source.value.slice(at).match(/^[ \t)]*(?:;|\{ ?)/);
        if (finish) source.setSelectionRange(at + finish[0].length, at + finish[0].length);
      }
      close();
      return;
    }
    if (event.key === "Tab" && event.shiftKey) editingHoles = false;
    if (!model) return;
    if (event.key === "Escape") { event.preventDefault(); close(); return; }
    if (event.shiftKey || event.ctrlKey || event.metaKey || event.altKey || !model.options.length) {
      close(); return;
    }
    if (event.key === "ArrowDown" || event.key === "ArrowUp") {
      event.preventDefault();
      const length = model.options.length;
      chooseWithEnter = true;
      activate((selected + (event.key === "ArrowDown" ? 1 : length - 1)) % length, true);
    } else if (insertionKey(event, model.options.length, chooseWithEnter)) {
      event.preventDefault(); insert();
    } else if (["ArrowLeft", "ArrowRight", "Home", "End", "PageDown", "PageUp"].includes(event.key)) close();
  });
  source.addEventListener("click", () => { editingHoles = false; close(); });
  source.addEventListener("blur", () => { editingHoles = false; close(); });
  list.addEventListener("mousedown", event => event.preventDefault());
  list.addEventListener("click", event => {
    const option = event.target.closest('[role="option"]');
    if (!option || !model) return;
    selected = Array.prototype.indexOf.call(list.children, option);
    insert();
  });
  trigger.addEventListener("click", () => {
    if (source.disabled) return;
    source.focus({preventScroll:true});
    show(true);
  });
  close();
  return {close};
}
