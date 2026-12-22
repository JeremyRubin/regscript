import {sha256, verifyBip340} from "./wasm/crypto.mjs";

const encoder = new TextEncoder();
const readHex = text => Uint8Array.from(text.match(/.{2}/g) ?? [], byte => parseInt(byte, 16));
const hex = bytes => Array.from(bytes, byte => byte.toString(16).padStart(2, "0")).join("");

function concat(...parts) {
  const all = new Uint8Array(parts.reduce((size, bytes) => size + bytes.length, 0));
  let pos = 0;
  for (const bytes of parts) {
    all.set(bytes, pos);
    pos += bytes.length;
  }
  return all;
}

function compact(n) {
  // These published cases only use one- and three-byte CompactSize values.
  return n < 253 ? Uint8Array.of(n) : Uint8Array.of(253, n & 255, n >>> 8);
}

function tagged(tag, ...message) {
  const key = sha256(encoder.encode(tag));
  return sha256(concat(key, key, ...message));
}

function authenticate({spentScriptHex, witness}, index) {
  const end = witness.length - Number(witness.at(-1)?.startsWith("50"));
  if (end < 2) throw new Error(`Input ${index} has no leaf and control block.`);
  const [payload, control] = witness.slice(end - 2, end).map(readHex);
  if (!control.length || control.length > 4097 || control.length % 32 !== 1 || !(control[0] & 1))
    throw new Error(`Input ${index} has an invalid control block.`);
  const version = control[0] & 254;
  const path = [hex(tagged("TapLeaf", Uint8Array.of(version), compact(payload.length), payload))];
  for (let pos = 1; pos < control.length; pos += 32) {
    const pair = [path.at(-1), hex(control.subarray(pos, pos + 32))].sort();
    path.push(hex(tagged("TapBranch", ...pair.map(readHex))));
  }
  if ("5220" + path.at(-1) !== spentScriptHex)
    throw new Error(`Input ${index} does not match its spent output’s Merkle root.`);
  const selector = payload[0] ?? 0x00;
  const active = version === 0xea && (selector <= 0x80 || selector === 0xff);
  let firstExport = 0, target = null;
  if (active) {
    if (end !== witness.length || end !== 2)
      throw new Error(`Input ${index} must contain only the delegation leaf and control block.`);
    firstExport = selector === 0xff ? path.length - 1 : Math.max(1, selector);
    if (firstExport >= path.length) throw new Error(`Input ${index} needs more sibling hashes for this delegation rule.`);
    target = selector === 0x00 ? hex(control.subarray(1, 33)) : path[firstExport];
  }
  return {path, exports: path.slice(firstExport), target, spentScriptHex, witness};
}

function sourceDigest(fixture, leaf) {
  const spent = fixture.spentOutputs.map(readHex);
  const hashTogether = parts => sha256(concat(...parts));
  return tagged("TapSighash", Uint8Array.of(0, 0), readHex(fixture.versionHex), readHex(fixture.lockTimeHex),
    hashTogether(fixture.prevouts.map(readHex)), hashTogether(spent.map(bytes => bytes.subarray(0, 8))),
    hashTogether(spent.map(bytes => bytes.subarray(8))), hashTogether(fixture.sequences.map(readHex)),
    sha256(readHex(fixture.outputHex)), Uint8Array.of(2, 0, 0, 0, 0),
    readHex(leaf), Uint8Array.of(0, 255, 255, 255, 255));
}

export const mutations = new Map([
  ["source-signature", "Change the first signature byte"],
  ["extra-argument", "Add an empty item to the second witness"],
  ["delegate-annex", "Add an annex to the second witness"],
  ["delegate-control", "Change the second input’s control block"],
]);

export function verifyDelegation(fixture, selected) {
  const scopeCase = typeof selected === "number" ? fixture.scopeCases[selected] : null;
  let inputs = scopeCase?.inputs;
  if (!scopeCase) {
    const [source, delegate] = fixture.witnesses.map(items => items.slice());
    if (selected === "source-signature") source[0] = "74" + source[0].slice(2);
    if (selected === "extra-argument") delegate.unshift("");
    if (selected === "delegate-annex") delegate.push("50");
    if (selected === "delegate-control") delegate[1] = delegate[1].slice(0, -2) + "5e";
    inputs = [source, delegate].map((witness, i) => ({witness, spentScriptHex: fixture.spentOutputs[i].slice(18)}));
  }

  const verified = [], steps = [];
  try {
    for (const [i, input] of inputs.entries()) verified.push(authenticate(input, i));
    if (!scopeCase) {
      const [signature, script, control] = inputs[0].witness;
      const message = sourceDigest(fixture, verified[0].path[0]);
      if (hex(message) !== fixture.sighashHex || control !== "c1" || !/^20[0-9a-f]{64}ac$/.test(script) ||
          !verifyBip340(readHex(script.slice(2, -2)), readHex(signature), message))
        throw new Error("Input 0 failed its BIP 340 signature check.");
    }
    const pending = new Set();
    for (let i = verified.length - 1; i >= 0; --i) {
      const {exports, target} = verified[i];
      const cleared = exports.filter(hash => pending.delete(hash));
      if (target !== null) pending.add(target);
      steps.push({i, cleared, target, pending: pending.size});
    }
    if (pending.size) throw new Error("An input requires a commitment that no earlier input provides.");
    return {ok:true, inputs, verified, steps, reason:scopeCase?.reason ?? "Input 0’s signature and both Merkle paths passed. The path used by input 0 provides the commitment that input 1 requires."};
  } catch (error) {
    return {ok:false, inputs, verified, steps, reason:error.message};
  }
}

function element(tag, text, ...children) {
  const node = document.createElement(tag);
  if (text) node.textContent = text;
  node.append(...children);
  return node;
}

export function showDelegation(container, fixture) {
  const picker = element("select");
  picker.id = "delegation-case";
  const signed = element("optgroup");
  signed.label = "Signed transaction";
  signed.append(new Option("Original signed transaction", "signed"));
  for (const [id, title] of mutations) signed.append(new Option(title, id));
  const scope = element("optgroup");
  scope.label = "Which inputs can authorize a spend?";
  fixture.scopeCases.forEach(({notation}, i) => scope.append(new Option(notation, String(i))));
  picker.append(signed, scope);
  const label = element("label", "Delegation case");
  label.htmlFor = picker.id;
  const report = element("div");
  report.setAttribute("aria-live", "polite");

  function render() {
    const value = picker.value;
    const selected = /^\d+$/.test(value) ? Number(value) : value;
    const result = verifyDelegation(fixture, selected);
    const state = element("h2", result.ok ? "Accepted" : "Rejected");
    state.dataset.state = result.ok ? "accepted" : "rejected";
    report.replaceChildren(state, element("p", result.reason));
    if (typeof selected === "number") {
      const sample = fixture.scopeCases[selected];
      if (!result.ok && !sample.valid) report.append(element("p", sample.reason));
      report.append(element("p", "X(Y,Z) selects leaf X with siblings Y then Z. These cases assume valid source scripts."));
    }
    if (result.steps.length) {
      const trace = element("ol");
      for (const step of result.steps) {
        const actions = [];
        if (step.cleared.length) actions.push(`satisfied ${step.cleared.length} request${step.cleared.length === 1 ? "" : "s"}`);
        if (step.target !== null) actions.push("requested a commitment from an earlier input");
        const pending = `${step.pending} ${step.pending === 1 ? "request" : "requests"} still open.`;
        const line = `Input ${step.i}${actions.length ? " " + actions.join(" and ") : " offered commitments from its path"}. ${pending}`;
        trace.append(element("li", line));
      }
      report.append(element("h3", "Check authorization from last input to first"), trace);
    }
    for (const [i, input] of result.inputs.entries()) {
      const list = element("ol");
      input.witness.forEach(item => list.append(element("li", "", element("code", item || "(empty)"))));
      const details = element("details", "", element("summary", `Input ${i} · witness and commitment`),
        element("p", "Spent scriptPubKey ", element("code", input.spentScriptHex)), list);
      const verified = result.verified[i];
      if (verified) {
        const exported = element("ul", "", ...verified.exports.map(hash => element("li", "", element("code", hash))));
        details.append(element("p", "Exported commitments"), exported);
        if (verified.target !== null)
          details.append(element("p", "Requested commitment ", element("code", verified.target)));
      }
      report.append(details);
    }
    if (selected === "signed") report.append(element("details", "", element("summary", "Serialized transaction"),
      element("code", fixture.transactionHex)));
  }
  picker.onchange = render;
  container.replaceChildren(label, picker, report);
  render();
}
