import {createRunner} from "./wasm/runtime.mjs";

self.onmessage = async event => {
  try {
    const vm = await createRunner();
    self.postMessage({result: vm.run(event.data)});
  } catch (error) {
    self.postMessage({error: error.message});
  }
};
