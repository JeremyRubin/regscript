const machine = document.querySelector("#machine");
const toggle = document.querySelector(".music-box button");
const reducedMotion = matchMedia("(prefers-reduced-motion: reduce)");

function updateControl() {
  toggle.hidden = Boolean(machine.error);
  toggle.title = machine.paused ? "Play animation" : "Pause animation";
  toggle.setAttribute("aria-label", toggle.title);
  toggle.classList.toggle("playing", !machine.paused);
}

function play() {
  machine.play().catch(error => {
    // Autoplay may be blocked or a pause may interrupt the first frame.
    if (!["NotAllowedError", "AbortError", "NotSupportedError"].includes(error.name)) throw error;
    updateControl();
  });
}

for (const event of ["play", "pause", "error"]) {
  machine.addEventListener(event, updateControl);
}
toggle.addEventListener("click", () => machine.paused ? play() : machine.pause());
reducedMotion.addEventListener("change", () => reducedMotion.matches ? machine.pause() : play());
updateControl();
if (!reducedMotion.matches) play();
