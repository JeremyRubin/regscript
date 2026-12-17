export const SCRIPT_LANGUAGES = ["RegScript", "GSR", "Simplicity"];

export function smallestScripts(sizes) {
  const byLanguage = sizes.map(({script, taggedProgram}) => Math.min(script, taggedProgram ?? script));
  const bytes = Math.min(...byLanguage);
  return {bytes, winners: byLanguage.map(size => size === bytes)};
}
