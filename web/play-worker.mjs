import {createRunner} from "./wasm/runtime.mjs";

const runner = createRunner();
let input;

self.onmessage = async ({data}) => {
  try {
    const vm = await runner;
    if (data.program !== undefined) input = {program: data.program, stream: data.stream, context: data.context, leafVersion: data.leafVersion};
    if (!input) throw new Error("Load a program before stepping.");
    if (data.step !== undefined) self.postMessage({debug: vm.debug(input, data.step)});
    else self.postMessage({result: vm.run(input)});
  } catch (error) {
    self.postMessage({error: error.message});
  }
};
