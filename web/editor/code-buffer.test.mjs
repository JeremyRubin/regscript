import assert from "node:assert/strict";
import test from "node:test";
import {highlight} from "./code-buffer.mjs";

test("assembly labels keep their names and properties together", () => {
  const html = highlight("CODEBLOCK! @READ { } # @notes\n@r1.length @data[1..4]", "assembly");
  assert.match(html, /class="tok-directive">CODEBLOCK!</);
  assert.match(html, /class="tok-reg">@READ</);
  assert.match(html, /class="tok-comment"># @notes</);
  assert.match(html, /class="tok-reg">@r1\.length</);
  assert.match(html, /class="tok-reg">@data<\/span>\[/);
});

test("layout checks highlight both label and whole-program page counts", () => {
  const html = highlight("ASSERT! @hot.pages == 1; ASSERT! PROGRAM.pages <= 64;", "assembly");
  assert.match(html, /class="tok-reg">@hot\.pages</);
  assert.match(html, /class="tok-reg">PROGRAM\.pages</);
});

test("assembly distinguishes cursor names from deltas and literal arguments", () => {
  const html = highlight("CALL f0 ARGS c0+=1 0xab CLOBBER;", "assembly");
  assert.match(html, /class="tok-reg">c0<\/span>\+=<span class="tok-literal">1</);
  assert.match(html, /class="tok-literal">0xab</);
});

test("typed byte literals keep escaped quotes, comment markers and markup inside the literal", () => {
  const html = highlight('u64be( 0xff ) ASCII("x\\"# <y>"); # note', "assembly");
  assert.equal(html, '<span class="tok-literal">u64be( 0xff )</span> ' +
    '<span class="tok-literal">ASCII("x\\"# &lt;y&gt;")</span>; <span class="tok-comment"># note</span>');
});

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
