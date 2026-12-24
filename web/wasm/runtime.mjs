// The C VM calls the local JS provider for legacy hashes and curve verification.
import {cryptoImports} from "./crypto.mjs";
const synthetic = {
  version: 2, lockTime: 0, sequence: 0xfffffffd, inputAmount: "100000",
  outpointHex: "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f00000000",
  spentScriptHex: "", outputHex: "905f0100000000000151",
  controlHex: "e9a4ee27330ea237496ec4a50138dd28f38548402f6e76936122efeadeacc6875e",
  annexHex: "",
};

function fromHex(value, field) {
  if (typeof value !== "string" || value.length % 2 || /[^0-9a-f]/i.test(value))
    throw new Error(`${field} must contain complete hexadecimal bytes.`);
  const bytes = new Uint8Array(value.length / 2);
  for (let i = 0; i < bytes.length; ++i)
    bytes[i] = Number.parseInt(value.slice(i * 2, i * 2 + 2), 16);
  return bytes;
}

function uint32(value, field) {
  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff)
    throw new Error(`${field} is outside the uint32 range.`);
  return value;
}

function compactWidth(n) {
  return n < 253 ? 1 : n <= 0xffff ? 3 : 5;
}

function outputSize(output) {
  if (output.length < 9) throw new Error("Missing serialized transaction output.");
  const view = new DataView(output.buffer, output.byteOffset, output.byteLength);
  const marker = output[8];
  let size = marker;
  if (marker === 253 && output.length >= 11) size = view.getUint16(9, true);
  else if (marker === 254 && output.length >= 13) size = view.getUint32(9, true);
  else if (marker >= 253) throw new Error("Invalid output script length.");
  const length = 8 + compactWidth(size) + size;
  if ((marker === 253 && size < 253) || (marker === 254 && size <= 0xffff) || length > output.length)
    throw new Error("Outputs must be canonically serialized TxOuts.");
  return length;
}

const reasons = [
  "The interpreter rejected the program or witness.",
  "",
  "The program and control path failed the spent output’s commitment check before execution.",
  "The browser host could not allocate or frame this input.",
];

// Snapshot in debug.c stores register and flat-stack spans, 64 bank previews and cursor ages.
function readSnapshot(vm, memory) {
  const address = vm.play_snapshot();
  const words = new Uint32Array(memory.buffer, address, 15);
  const [stage, offset, previousOffset, step, spent, remaining, dispatches, hashCalls, hashBlocks,
    streamOffset, mainDepth, altDepth, ordinal, bankCount, cursorCount] = words;
  const mainStart = 2 * 15, altStart = mainStart + 2 * 3, bankStart = altStart + 2 * 3;
  const cursorStart = bankStart + 7 * 64;
  const spans = new Uint32Array(memory.buffer, address + words.byteLength, cursorStart + 2 * cursorCount);
  function values(first, count) {
    return Array.from({length: count}, (_, i) => {
      const index = first + 2 * i;
      const [start, length] = spans.subarray(index, index + 2);
      return Array.from(memory.subarray(start, start + length), b => b.toString(16).padStart(2, "0")).join("");
    });
  }
  const nullable = value => value === 0xffffffff ? null : value;
  const phase = ["entry", "scan", "execute", "exit", "execute", "schedule"][stage];
  const banks = Array.from({length: bankCount}, (_, id) => {
    const offset = bankStart + 7 * id;
    const count = spans[offset];
    return {count, newest: values(offset + 1, Math.min(3, count))};
  });
  const cursors = Array.from({length: cursorCount}, (_, id) => {
    const offset = cursorStart + 2 * id;
    return {bank: spans[offset], age: spans[offset + 1]};
  });
  return {phase, paused: stage === 4, offset: nullable(offset), previousOffset: nullable(previousOffset),
    step, spent, remaining, dispatches, hashCalls, hashBlocks, streamOffset, mainDepth, altDepth,
    ordinal: nullable(ordinal), registers: stage >= 3 ? values(0, 15) : [],
    banks, cursors, mainTop: values(mainStart, Math.min(3, mainDepth)), altTop: values(altStart, Math.min(3, altDepth))};
}

function debugBoundary(execute, read, target, witnessBytes, streamLength, deque) {
  const status = execute(target);
  let point = read();
  let state = "rejected", reason = reasons[status];
  if (point.paused) {
    state = "paused";
    reason = "";
  } else if (status === 1) {
    state = point.phase === "scan" ? "reserved" : "accepted";
  } else if (point.phase === "execute") {
    // A rejected operation can have partially consumed operands. Replaying
    // to its starting boundary reconstructs coherent pre-instruction values.
    execute(point.step);
    point = read();
    if (!point.paused) throw new Error("Could not reproduce the failing instruction boundary.");
    ++point.step;
    if (status === 0) reason = "The highlighted instruction failed. Values are shown before the attempt.";
  } else if (point.phase === "exit") {
    const pending = [];
    if (point.streamOffset !== streamLength) pending.push("unread witness bytes");
    if (!deque && point.mainDepth) pending.push("values on the main stack");
    if (!deque && point.altDepth) pending.push("values on the alternate stack");
    if (pending.length) reason = "Program ended with " + pending.join(" and ") + ".";
  } else if (point.phase === "schedule") {
    reason = "The routine schedule failed at the highlighted token.";
  } else if (point.phase === "scan") {
    reason = "The structural scan rejected the encoding before execution.";
  } else if (status === 0) {
    reason = "The witness failed entry checks before execution.";
  }
  delete point.paused;
  return {...point, state, reason, witnessBytes, deque};
}

export async function createRunner({wasmBytes} = {}) {
  if (wasmBytes === undefined) {
    const response = await fetch(new URL("./register.wasm", import.meta.url));
    if (!response.ok) throw new Error(`WASM download failed (HTTP ${response.status}).`);
    wasmBytes = await response.arrayBuffer();
  }
  let memory;
  const imports = {crypto: cryptoImports(() => memory)};
  const {instance} = await WebAssembly.instantiate(wasmBytes, imports);
  const vm = instance.exports;
  memory = new Uint8Array(vm.memory.buffer);

  function verify({program, stream, context, leafVersion = 0xda}, step) {
    if (!(program instanceof Uint8Array) || !(stream instanceof Uint8Array))
      throw new Error("Program and stream must be byte arrays.");
    const isSynthetic = context == null;
    const tx = isSynthetic ? synthetic : context;
    const version = uint32(tx.version, "Version");
    const lockTime = uint32(tx.lockTime, "Lock time");
    const sequence = uint32(tx.sequence, "Sequence");
    const amount = new Uint8Array(8);
    if (typeof tx.inputAmount !== "string" || !/^\d{1,20}$/.test(tx.inputAmount) ||
        BigInt(tx.inputAmount) > 0xffffffffffffffffn)
      throw new Error("Input amount must be a decimal uint64 string.");
    new DataView(amount.buffer).setBigUint64(0, BigInt(tx.inputAmount), true);
    const control = fromHex(tx.controlHex, "Control block");
    if (isSynthetic) {
      if (![0xda, 0xe8, 0xf6].includes(leafVersion)) throw new Error("Unknown RegScript leaf version.");
      control[0] = leafVersion | 1;
    }
    const annex = fromHex(tx.annexHex ?? "", "Annex");
    const outpoint = fromHex(tx.outpointHex, "Outpoint");
    const spentScript = fromHex(tx.spentScriptHex, "Spent scriptPubKey");
    const outputs = fromHex(tx.outputHex, "Outputs");
    const firstSize = outputSize(outputs);
    for (let offset = firstSize; offset < outputs.length;)
      offset += outputSize(outputs.subarray(offset));
    const fields = [stream, program, control, annex, outpoint, amount, spentScript,
                    outputs.subarray(0, firstSize), outputs.subarray(firstSize)];
    if (fields.reduce((sum, bytes) => sum + bytes.length, 0) > 4_100_000)
      throw new Error("Input exceeds the 4,100,000-byte playground buffer.");
    const lengths = new DataView(vm.memory.buffer, vm.play_lengths(), 4 * fields.length);
    let offset = vm.play_input();
    for (const [i, bytes] of fields.entries()) {
      lengths.setUint32(i * 4, bytes.length, true);
      memory.set(bytes, offset);
      offset += bytes.length;
    }
    const witness = fields.slice(0, annex.length ? 4 : 3);
    const witnessBytes = 1 + witness.reduce((sum, bytes) => sum + compactWidth(bytes.length) + bytes.length, 0);
    if (step !== undefined) {
      const execute = stop => vm.play_debug(version, lockTime, sequence, isSynthetic, stop);
      const target = step === "end" ? 0x7fffffff : step;
      if (!Number.isInteger(target) || target < 0 || target > 0x7fffffff)
        throw new Error("Debug step must be a nonnegative 31-bit integer or end.");
      return debugBoundary(execute, () => readSnapshot(vm, memory), target, witnessBytes, stream.length, control[0] === 0xdb);
    }
    const status = vm.play_run(version, lockTime, sequence, isSynthetic);
    const ok = status === 1;
    const counters = new DataView(vm.memory.buffer, vm.play_result(), 20);
    const [spent, remaining, dispatches, hashCalls, hashBlocks] =
      Array.from({length: 5}, (_, i) => ok ? counters.getUint32(i * 4, true) : 0);
    // The older tape schedule can finish without entering an ordinary body.
    const successMarker = ok && control[0] !== 0xf7 && !vm.play_normal_exit();
    return {ok, reason: reasons[status], spent, remaining, dispatches, hashCalls, hashBlocks,
            witnessBytes, successMarker};
  }
  return {run: input => verify(input), debug: (input, step = 0) => verify(input, step)};
}
