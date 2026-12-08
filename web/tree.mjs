const figure = document.querySelector(".tree-plot");
const canvas = figure.querySelector("canvas");
const leaves = figure.querySelector(".tree-leaves");
const caption = document.querySelector("#tree-caption");
let selected = 2;
let interacted = false;
const x = (depth, id) => (id + 0.5) / (2 ** depth);
const ys = [0.16, 0.35, 0.55, 0.79];

function render() {
  const {width, height} = figure.getBoundingClientRect();
  if (!width || !height) return;
  const scale = window.devicePixelRatio || 1;
  canvas.width = Math.round(width * scale);
  canvas.height = Math.round(height * scale);
  const g = canvas.getContext("2d");
  g.scale(scale, scale);
  const px = (d, n) => (0.035 + 0.93 * x(d, n)) * width;
  const py = d => ys[d] * height;
  for (let d = 0; d <= 3; d++) {
    for (let n = 0; n < (1 << d); n++) {
      const onPath = n === (selected >> (3 - d));
      const sibling = d > 0 && n === ((selected >> (3 - d)) ^ 1);
      const cx = px(d, n), cy = py(d);
      if (d) {
        g.beginPath(); g.moveTo(px(d - 1, n >> 1), py(d - 1)); g.lineTo(cx, cy);
        g.strokeStyle = onPath ? "#8ae0b4" : sibling ? "#b49163" : "#406158";
        g.lineWidth = onPath ? 2.5 : 1.2; g.stroke();
      }
    }
  }
  for (let d = 0; d < 3; d++) {
    for (let n = 0; n < (1 << d); n++) {
      const onPath = n === (selected >> (3 - d));
      const sibling = d > 0 && n === ((selected >> (3 - d)) ^ 1);
      const cx = px(d, n), cy = py(d);
      g.beginPath(); g.arc(cx, cy, d ? 8 : 10, 0, 2 * Math.PI);
      g.fillStyle = onPath ? "#99e9b9" : sibling ? "#f3be7e" : "#233e36"; g.fill();
      g.strokeStyle = onPath ? "#b9f8d1" : sibling ? "#f5ca93" : "#58756d"; g.lineWidth = 1.4; g.stroke();
      g.fillStyle = onPath ? "#28654c" : sibling ? "#765531" : "#456256"; g.fillRect(cx-2,cy-2,4,4);
    }
  }
  for (const [i, btn] of Array.from(leaves.children).entries()) {
    btn.style.left = px(3, i) + "px"; btn.style.top = py(3) + "px";
    btn.setAttribute("aria-pressed", String(selected === i));
    btn.classList.toggle("sibling", (selected ^ 1) === i);
  }
  if (interacted) caption.textContent = `Leaf ${selected} · 3 sibling hashes`;
}
for (let i = 0; i < 8; i++) {
  const button = document.createElement("button");
  button.type = "button";
  button.textContent = i;
  button.setAttribute("aria-label", `Trace the proof for leaf ${i}`);
  button.addEventListener("click", () => { selected = i; interacted = true; render(); });
  leaves.append(button);
}
new ResizeObserver(render).observe(figure);
render();
