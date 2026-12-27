// The native textarea owns selection, undo, scrolling and accessibility.
// Paint just its visible lines so the full signature verifiers stay editable.
// Highlight and complete partially typed literals without treating the
// punctuation inside an ASCII string as part of the assembly grammar.
const typed = /\b(?:[aA][sS][cC][iI][iI]\([ \t]*"(?:[^"\\\r\n]|\\[^\r\n])*"?|[uU]64[bB][eE]\([ \t]*(?:0[xX][\da-fA-F]*|\d*))[ \t]*\)?/.source;
const literalOrComment = new RegExp("#[^\\r\\n]*|" + typed, "g");

export function maskTypedLiterals(text) {
  return text.replace(literalOrComment, token => token[0] === "#" ? token : "_".repeat(token.length));
}

const tokens = {
  assembly: new RegExp(
    String.raw`(?<hole>‹[^‹›\n]*›)|` +
    String.raw`(?<comment>#[^\n]*)|` +
    String.raw`(?<literal>${typed}|\b0[xX][\da-fA-F]*\b|\b\d+(?:[cC][uU])?\b)|` +
    String.raw`(?<reg>@[A-Za-z]\w*(?:\.(?:start|end|length|pages))?\b|\bPROGRAM\.(?:length|pages)\b|\b(?:[bcfmrz]\d+|push|pop|stack|i)\b)|` +
    String.raw`(?<directive>\b[A-Za-z][A-Za-z\d_]*!)|` +
    String.raw`(?<op>\b[A-Z][A-Z\d_|]*\b)`, "g"),
  gsr: /(?<comment>#[^\n]*)|(?<literal>\b0x[\da-f]+\b|\b\d+\b)|(?<reg>(?<=\bOP_MACRO\s|\bOP_CALLMACRO\s)\w+)|(?<op>\bOP_[A-Z0-9]+\b)/gi,
  simplicity: /(?<comment>\/\/[^\n]*)|(?<literal>\b0x[\da-fA-F]+\b|\b\d+\b|"[^"\n]*")|(?<reg>\b(?:jet|witness)::\w+|\bu\d+\b|\b(?:bool|Ctx8|Signature|Option|Either|List)\b)|(?<op>\b(?:fn|let|type|match|true|false|simc|Some|None|Left|Right|assert|panic|array_fold|fold|for_while|unwrap(?:_left|_right)?)\b)/g,
};

const escaped = text => text.replace(/[&<>]/g, c => ({"&":"&amp;", "<":"&lt;", ">":"&gt;"}[c]));

export function highlight(text, language) {
  let html = "", offset = 0;
  for (const token of text.matchAll(tokens[language])) {
    const style = Object.keys(token.groups).find(key => token.groups[key] !== undefined);
    html += escaped(text.slice(offset, token.index)) + `<span class="tok-${style}">${escaped(token[0])}</span>`;
    offset = token.index + token[0].length;
  }
  return html + escaped(text.slice(offset));
}

export function attachCodeBuffer(pane, language, onCursor) {
  const field = pane.querySelector("textarea");
  const ink = pane.querySelector(".highlight > span");
  const gutter = pane.querySelector(".gutter > span");
  let lines = [""], starts = [0], firstDrawn = -1, endDrawn = -1;

  function draw() {
    if (!field.clientHeight) return;
    const height = parseFloat(getComputedStyle(field).lineHeight);
    const first = Math.max(0, Math.floor(field.scrollTop / height) - 1);
    const end = Math.min(lines.length, first + Math.ceil(field.clientHeight / height) + 3);
    if (first !== firstDrawn || end !== endDrawn) {
      ink.innerHTML = highlight(lines.slice(first, end).join("\n"), language) + "\n";
      gutter.textContent = Array.from({length:end - first}, (_, i) => first + i + 1).join("\n");
      firstDrawn = first;
      endDrawn = end;
    }
    const y = first * height - field.scrollTop;
    ink.style.transform = `translate(${-field.scrollLeft}px, ${y}px)`;
    gutter.style.transform = `translateY(${y}px)`;
  }

  function cursor() {
    if (!field.clientHeight) return;
    const position = field.selectionStart;
    let lo = 0, hi = starts.length;
    while (lo + 1 < hi) {
      const middle = Math.floor((lo + hi) / 2);
      if (starts[middle] <= position) lo = middle;
      else hi = middle;
    }
    onCursor(`Ln ${lo + 1}, Col ${position - starts[lo] + 1}`);
  }

  function refresh() {
    lines = field.value.split("\n");
    pane.style.setProperty("--line-digits", String(lines.length).length + "ch");
    starts = [0];
    for (let i = 1; i < lines.length; i++) starts.push(starts[i - 1] + lines[i - 1].length + 1);
    firstDrawn = -1;
    draw();
    cursor();
  }

  function load(text, entryPoint = 0) {
    field.value = text;
    field.setSelectionRange(entryPoint, entryPoint);
    refresh();
    field.scrollLeft = 0;
    const line = text.slice(0, entryPoint).split("\n").length - 1;
    field.scrollTop = entryPoint ? line * parseFloat(getComputedStyle(field).lineHeight) : 0;
    draw();
  }

  field.addEventListener("input", refresh);
  field.addEventListener("scroll", draw);
  for (const event of ["keyup", "click", "select"]) field.addEventListener(event, cursor);
  new ResizeObserver(draw).observe(field);
  return {field, load, draw, cursor};
}
