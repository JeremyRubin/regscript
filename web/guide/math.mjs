import { readFileSync } from 'node:fs';
import katex from 'katex';

const formulas = JSON.parse(readFileSync(0, 'utf8'));
const markup = formulas.map(([tex, displayMode]) =>
  katex.renderToString(tex, { displayMode, output: 'mathml' })
);
process.stdout.write(JSON.stringify(markup));
