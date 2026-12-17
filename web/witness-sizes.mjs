export const SCRIPT_LANGUAGES = ["RegScript", "GSR", "Simplicity"];

export function witnessPlacements(sizes) {
  const best = sizes.map(size => size ? Math.min(size.witness, size.taggedWitness ?? size.witness) : Infinity);
  return best.map(bytes => {
    if (!Number.isFinite(bytes)) return null;
    return {bytes, place: 1 + best.filter(other => other < bytes).length};
  });
}
