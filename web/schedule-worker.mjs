import {assemble} from "./editor/assembly.mjs";
import {createCodec} from "./editor/schedule-codec.mjs";
import {review} from "./editor/schedule.mjs";

// A worker owns one decoded program. A new edit discards the whole review,
// including the layout search and any evidence tied to the previous bytes.
let current;
self.onmessage = async ({data}) => {
  try {
    if (data.tryLayout) {
      self.postMessage({trial:current.alternative()});
      return;
    }
    const {program, original} = data;
    let sample = data.sample;
    if (original) {
      const bytes = assemble(original);
      if (bytes.length !== program.length || !bytes.every((b, i) => b === program[i])) sample = undefined;
    }
    const response = await fetch(new URL("./wasm/schedule.wasm", import.meta.url));
    if (!response.ok) throw new Error(`Decoder download failed (HTTP ${response.status}).`);
    const codec = await createCodec(await response.arrayBuffer());
    current = review(codec, program, sample);
    self.postMessage({info:current.info, explain:sample?.explain});
  } catch (error) {
    self.postMessage({error:error.message || "Could not analyze this program.", tryLayout:data.tryLayout});
  }
};
