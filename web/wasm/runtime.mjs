// The C VM calls the local JS provider for legacy hashes and registered curves.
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

function checkOutput(output) {
  if (output.length < 9) throw new Error("Missing serialized transaction output.");
  const view = new DataView(output.buffer, output.byteOffset, output.byteLength);
  const marker = output[8];
  let size = marker;
  if (marker === 253 && output.length >= 11) size = view.getUint16(9, true);
  else if (marker === 254 && output.length >= 13) size = view.getUint32(9, true);
  else if (marker >= 253) throw new Error("Invalid output script length.");
  if ((marker === 253 && size < 253) || (marker === 254 && size <= 0xffff) ||
      output.length !== 8 + compactWidth(size) + size)
    throw new Error("Output must contain one canonically serialized TxOut.");
}

const reasons = [
  "The interpreter rejected the program or witness.",
  "",
  "The program and control path do not match the fixture’s spent output.",
  "This browser host supports registered curves. Explicit curve parameters are unavailable.",
  "The browser host could not allocate or frame this input.",
];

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

  function run({program, stream, context}) {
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
    const annex = fromHex(tx.annexHex ?? "", "Annex");
    const outpoint = fromHex(tx.outpointHex, "Outpoint");
    const spentScript = fromHex(tx.spentScriptHex, "Spent scriptPubKey");
    const output = fromHex(tx.outputHex, "Output");
    checkOutput(output);

    const fields = [stream, program, control, annex, outpoint, amount, spentScript, output];
    if (fields.reduce((sum, bytes) => sum + bytes.length, 0) > 4_100_000)
      throw new Error("Input exceeds the 4,100,000-byte playground buffer.");
    const lengths = new DataView(vm.memory.buffer, vm.play_lengths(), 4 * fields.length);
    let offset = vm.play_input();
    for (const [i, bytes] of fields.entries()) {
      lengths.setUint32(i * 4, bytes.length, true);
      memory.set(bytes, offset);
      offset += bytes.length;
    }
    const status = vm.play_run(version, lockTime, sequence, isSynthetic);
    const ok = status === 1;
    const counters = new DataView(vm.memory.buffer, vm.play_result(), 20);
    const [spent, remaining, dispatches, hashCalls, hashBlocks] =
      Array.from({length: 5}, (_, i) => ok ? counters.getUint32(i * 4, true) : 0);
    const witness = fields.slice(0, annex.length ? 4 : 3);
    const witnessBytes = 1 + witness.reduce((sum, bytes) => sum + compactWidth(bytes.length) + bytes.length, 0);
    // An ordinary nonempty program dispatches at least one instruction.
    const successMarker = ok && program.length !== 0 && dispatches === 0;
    return {ok, reason: reasons[status], spent, remaining, dispatches, hashCalls, hashBlocks,
            witnessBytes, successMarker};
  }
  return {run};
}
