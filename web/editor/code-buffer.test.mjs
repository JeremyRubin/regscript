import assert from "node:assert/strict";
import test from "node:test";
import {highlight} from "./code-buffer.mjs";

test("GSR comments preserve source text and cannot inject markup", () => {
  const html = highlight("OP_SHA256 0x0102 OP_CALLMACRO node # <img> & OP_DROP", "gsr");
  assert.equal(html, '<span class="tok-op">OP_SHA256</span> <span class="tok-literal">0x0102</span> ' +
    '<span class="tok-op">OP_CALLMACRO</span> <span class="tok-reg">node</span> ' +
    '<span class="tok-comment"># &lt;img&gt; &amp; OP_DROP</span>');
});

test("Simplicity highlights native jets and typed witness expressions", () => {
  const html = highlight("jet::eq_256(witness::DIGEST, 0xff) // <u256>", "simplicity");
  assert.match(html, /class="tok-reg">jet::eq_256</);
  assert.match(html, /class="tok-reg">witness::DIGEST</);
  assert.match(html, /class="tok-comment">\/\/ &lt;u256&gt;</);
});
