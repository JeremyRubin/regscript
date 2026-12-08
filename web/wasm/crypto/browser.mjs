// Public verification callbacks. The curve table is generated from the suite's
// registered domains by rebuild.mjs and embedded in the browser bundle.
import {weierstrassN} from "@noble/curves/abstract/weierstrass";
import {Field} from "@noble/curves/abstract/modular";
import {decodeDomain, explicitEquation} from "./explicit.mjs";
import {bytesToNumberBE} from "@noble/curves/utils";
import {sha1, ripemd160} from "@noble/hashes/legacy";
import {sha256} from "@noble/hashes/sha2";
import {concatBytes} from "@noble/hashes/utils";

const curves = REGISTERED_DOMAINS.map(fields => {
  const [p, a, b, Gx, Gy, n] = fields.map(BigInt);
  return weierstrassN({p, a, b, Gx, Gy, n, h: 1n});
});
const challengeTag = sha256(new TextEncoder().encode("BIP0340/challenge"));
const expandTag = sha256(new TextEncoder().encode("RegisterScript/BIP340SCHNORR/expand"));

function challenge(width, rx, pk, message) {
  const transcript = concatBytes(rx, pk, message);
  const digest = [sha256(concatBytes(challengeTag, challengeTag, transcript))];
  for (let i = 1; 32 * i < width; ++i)
    digest.push(sha256(concatBytes(expandTag, expandTag, Uint8Array.of(i), transcript)));
  return bytesToNumberBE(concatBytes(...digest).subarray(0, width));
}

function verify(domain, Point, pk, signature, msg) {
  const {p, n, a, b} = domain;
  const F = Point ? Point.Fp : Field(p);
  const rx = signature.subarray(0, pk.length);
  const r = bytesToNumberBE(rx), s = bytesToNumberBE(signature.subarray(pk.length));
  const x = bytesToNumberBE(pk);
  if (p % 4n !== 3n || x >= p || r >= p || s >= n) return false;

  // Check the lift before choosing the even representative.
  const rhs = F.create(x * x * x + a * x + b);
  let y = F.pow(rhs, (p + 1n) / 4n);
  if (F.sqr(y) !== rhs) return false;
  if (y & 1n) y = F.neg(y);
  const e = challenge(pk.length, rx, pk, msg) % n;
  if (!Point) return explicitEquation(domain, s, e, x, y, r);
  const publicPoint = Point.fromAffine({x, y});
  const R = Point.BASE.multiplyUnsafe(s).subtract(publicPoint.multiplyUnsafe(e));
  if (R.is0()) return false;
  const affine = R.toAffine();
  return affine.x === r && (affine.y & 1n) === 0n;
}

export {sha256};

export function verifyBip340(publicKey, signature, message) {
  if (publicKey.length !== 32 || signature.length !== 64 || message.length !== 32) return false;
  const secp256k1 = curves[0];
  return verify(secp256k1.CURVE(), secp256k1, publicKey, signature, message);
}

export function cryptoImports(getMemory) {
  function check(domain, Point, width, pk, signature, message) {
    const memory = getMemory();
    return verify(domain, Point, memory.subarray(pk, pk + width),
                  memory.subarray(signature, signature + 2 * width),
                  memory.subarray(message, message + 32));
  }

  return {
    legacy_hash(kind, input, length, output) {
      const memory = getMemory();
      const value = memory.subarray(input, input + length);
      memory.set((kind === 1 ? sha1 : ripemd160)(value), output);
    },
    registered_schnorr(id, width, pk, signature, message) {
      const Point = curves[id];
      return check(Point.CURVE(), Point, width, pk, signature, message);
    },
    explicit_domain(pointer, length) {
      return decodeDomain(getMemory().subarray(pointer, pointer + length)) !== null;
    },
    explicit_schnorr(pointer, width, pk, signature, message) {
      const domain = decodeDomain(getMemory().subarray(pointer, pointer + 1 + 6 * width));
      return domain !== null && check(domain, null, width, pk, signature, message);
    },
  };
}
