// Explicit LOADCURVE domains may be composite or singular. Their projective
// formulas and joint multiplication order are observable consensus behavior.
import {mod} from "@noble/curves/abstract/modular";
import {bytesToNumberBE} from "@noble/curves/utils";

export function decodeDomain(bytes) {
  const width = bytes[0];
  if (!width || width > 66 || bytes.length !== 1 + 6 * width || bytes[1] === 0) return null;
  const fields = [];
  for (let pos = 1; pos < bytes.length; pos += width)
    fields.push(bytesToNumberBE(bytes.subarray(pos, pos + width)));
  const [p, a, b, gx, gy, n] = fields;
  if (p < 5n || !(p & 1n) || n < 2n || [a, b, gx, gy].some(field => field >= p)) return null;
  if ((gy * gy - gx * gx * gx - a * gx - b) % p !== 0n) return null;
  return {p, a, b, gx, gy, n};
}

const identity = [0n, 1n, 0n];

function point(p, x, y, z) {
  z = mod(z, p);
  return z === 0n ? identity : [mod(x, p), mod(y, p), z];
}

function double({p, a}, [x, y, z]) {
  if (!z) return identity;
  const yy = y * y % p, zz = z * z % p;
  const s = 4n * x * yy % p, m = (3n * x * x + a * zz * zz) % p;
  const nx = mod(m * m - 2n * s, p);
  return point(p, nx, m * (s - nx) - 8n * yy * yy, 2n * y * z);
}

function add(domain, left, right) {
  const {p} = domain;
  const [x1, y1, z1] = left, [x2, y2, z2] = right;
  if (!z1) return right;
  if (!z2) return left;
  const zz1 = z1 * z1 % p, zz2 = z2 * z2 % p;
  const u1 = x1 * zz2 % p, u2 = x2 * zz1 % p;
  const s1 = y1 * zz2 * z2 % p, s2 = y2 * zz1 * z1 % p;
  const h = mod(u2 - u1, p), r = mod(s2 - s1, p);
  if (!h) return r ? identity : double(domain, left);
  const hh = h * h % p, j = h * hh % p, v = u1 * hh % p;
  const nx = mod(r * r - j - 2n * v, p);
  return point(p, nx, r * (v - nx) - s1 * j, z1 * z2 * h);
}

// A nonunit has no inverse. That is a normal false signature result.
function inverseOrZero(z, p) {
  let a = p, b = z, x = 0n, y = 1n;
  while (b) {
    const q = a / b;
    [a, b] = [b, a % b];
    [x, y] = [y, x - q * y];
  }
  return a === 1n ? mod(x, p) : 0n;
}

export function explicitEquation(domain, s, e, px, py, r) {
  const {p, gx, gy} = domain;
  const g = [gx, gy, 1n], d = [px, mod(-py, p), 1n];
  const table = [identity, d, g, add(domain, g, d)];
  let acc = identity;
  const bits = (s | e).toString(2).length;
  for (let i = bits - 1; i >= 0; --i) {
    const bit = BigInt(i);
    const index = Number(2n * ((s >> bit) & 1n) + ((e >> bit) & 1n));
    acc = add(domain, double(domain, acc), table[index]);
  }
  const [x, y, z] = acc;
  const inv = inverseOrZero(z, p);
  if (!inv) return false;
  const inv2 = inv * inv % p;
  return x * inv2 % p === r && ((y * inv2 * inv % p) & 1n) === 0n;
}
