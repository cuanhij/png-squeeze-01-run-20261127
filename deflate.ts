// A small DEFLATE compressor written from the format's own specification
// (RFC 1951): hash-chain LZ77 matching, an optimal parse by dynamic
// programming over exact Huffman costs, length-limited Huffman codes built
// with a heap and the standard overflow redistribution, and a dynamic-Huffman
// block (a fixed-Huffman block is tried too, and the smaller is kept).
// The output is one zlib stream (RFC 1950 wrapper). Pure Node built-ins.
//
// The parse is optimal for the costs it is given: literal cost is the code
// length of the byte, a match of length L at distance D costs the length
// code's length plus its extra bits plus the distance code's length plus its
// extra bits. The first parse runs on fixed-Huffman costs; the symbol
// frequencies it produces give a dynamic Huffman, whose costs drive a
// second parse, and the better of the two encodings is kept.

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Length symbol (257..285) and extra bits for a match length 3..258.
// (Uint16: the symbols exceed one byte.)
const LEN_SYM = new Uint16Array(259);
const LEN_SYM_EXTRA = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const from = LEN_BASE[s];
  const to = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
  for (let l = from; l <= to; l++) {
    LEN_SYM[l] = 257 + s;
    LEN_SYM_EXTRA[l] = LEN_EXTRA[s];
  }
}
// Distance symbol (0..29) and extra bits for a distance 1..32768.
const DIST_SYM = new Uint8Array(32769);
const DIST_SYM_EXTRA = new Uint8Array(32769);
for (let s = 0; s < 30; s++) {
  const from = DIST_BASE[s];
  const to = s === 29 ? 32768 : DIST_BASE[s + 1] - 1;
  for (let d = from; d <= to; d++) {
    DIST_SYM[d] = s;
    DIST_SYM_EXTRA[d] = DIST_EXTRA[s];
  }
}
// The length ranges one length symbol covers: within a range the code cost
// is the same, so the parse only needs the longest length of each range.
const LEN_RANGES = [];
for (let s = 0; s < 29; s++) {
  LEN_RANGES.push([LEN_BASE[s], s === 28 ? 258 : LEN_BASE[s + 1] - 1]);
}

// Fixed Huffman code lengths (RFC 1951 section 3.2.6).
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

// ---------------------------------------------------------------------------
// Adler-32 (RFC 1950).
// ---------------------------------------------------------------------------
function adler32(data) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length; ) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) {
      a += data[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------------------
// Length-limited Huffman code lengths from symbol frequencies.
// ---------------------------------------------------------------------------
function buildLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const syms = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) syms.push(s);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  // Huffman depths of `f`, from a heap-built tree. Ties break by the lower
  // symbol first, so the result is deterministic.
  const depthsOf = (f) => {
    const heap = [];
    const push = (node) => {
      heap.push(node);
      let i = heap.length - 1;
      while (i > 0) {
        const p = (i - 1) >> 1;
        if (heap[p][0] < heap[i][0] || (heap[p][0] === heap[i][0] && heap[p][1] <= heap[i][1])) break;
        const t = heap[p];
        heap[p] = heap[i];
        heap[i] = t;
        i = p;
      }
    };
    const pop = () => {
      const top = heap[0];
      const last = heap.pop();
      if (heap.length > 0) {
        heap[0] = last;
        let i = 0;
        for (;;) {
          const l = i * 2 + 1;
          const r = l + 1;
          let m = i;
          if (l < heap.length && (heap[l][0] < heap[m][0] || (heap[l][0] === heap[m][0] && heap[l][1] < heap[m][1]))) m = l;
          if (r < heap.length && (heap[r][0] < heap[m][0] || (heap[r][0] === heap[m][0] && heap[r][1] < heap[m][1]))) m = r;
          if (m === i) break;
          const t = heap[m];
          heap[m] = heap[i];
          heap[i] = t;
          i = m;
        }
      }
      return top;
    };
    for (const s of syms) push([f[s], s]);
    const nodes = [];
    let next = n;
    while (heap.length > 1) {
      const a = pop();
      const b = pop();
      const id = next++;
      nodes[id] = [a, b];
      push([a[0] + b[0], -id]);
    }
    const root = pop();
    const depth = new Uint8Array(n);
    const walk = (node, d) => {
      if (node[1] >= 0) {
        depth[node[1]] = d;
        return;
      }
      const kids = nodes[-node[1]];
      walk(kids[0], d + 1);
      walk(kids[1], d + 1);
    };
    walk(root, 0);
    return depth;
  };
  // A Huffman tree can run deeper than the limit when the frequencies are
  // very skewed. Halving every frequency (never below 1) and rebuilding
  // flattens it; once all frequencies are 1 the depth is at most
  // ceil(log2(symbols)), so this always finishes, and the lengths it
  // returns are always a valid prefix code.
  let f = Uint32Array.from(freq);
  for (;;) {
    const depth = depthsOf(f);
    let max = 0;
    for (const s of syms) if (depth[s] > max) max = depth[s];
    if (max <= maxBits) {
      for (const s of syms) lengths[s] = depth[s];
      return lengths;
    }
    let changed = false;
    for (const s of syms) {
      if (f[s] > 1) {
        f[s] = (f[s] + 1) >> 1;
        changed = true;
      }
    }
    if (!changed) {
      // All frequencies are 1: a balanced tree, depth <= 9 for these
      // alphabets. If it still does not fit, something is wrong; fall
      // back to the shallowest possible assignment.
      for (const s of syms) lengths[s] = Math.min(depth[s], maxBits);
      return lengths;
    }
  }
}

// Canonical Huffman codes from code lengths: returns {codes, lengths} with
// codes the bit-reversed values, ready to be written LSB-first.
function canonicalCodes(lengths) {
  const n = lengths.length;
  const maxLen = Math.max(0, ...lengths);
  const blCount = new Int32Array(maxLen + 1);
  for (let i = 0; i < n; i++) blCount[lengths[i]]++;
  blCount[0] = 0;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len === 0) continue;
    codes[i] = nextCode[len]++;
  }
  // Reverse each code's bits: DEFLATE writes a Huffman code most
  // significant bit first into the LSB-first stream.
  const rev = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len === 0) continue;
    let c = codes[i];
    let r = 0;
    for (let k = 0; k < len; k++) {
      r = (r << 1) | (c & 1);
      c >>>= 1;
    }
    rev[i] = r;
  }
  return { codes: rev, lengths };
}

// ---------------------------------------------------------------------------
// Bit writer: bits accumulate LSB-first.
// ---------------------------------------------------------------------------
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(capacity);
    this.pos = 0;
    this.bitBuf = 0;
    this.bitCnt = 0;
  }
  grow(need) {
    if (this.pos + need <= this.buf.length) return;
    const next = new Uint8Array(Math.max(this.buf.length * 2, this.pos + need + 1024));
    next.set(this.buf.subarray(0, this.pos));
    this.buf = next;
  }
  write(value, count) {
    this.bitBuf |= value << this.bitCnt;
    this.bitCnt += count;
    while (this.bitCnt >= 8) {
      this.grow(1);
      this.buf[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf >>>= 8;
      this.bitCnt -= 8;
    }
  }
  writeCode(code, len) {
    this.write(code, len);
  }
  finish() {
    if (this.bitCnt > 0) {
      this.grow(1);
      this.buf[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf = 0;
      this.bitCnt = 0;
    }
    return this.buf.subarray(0, this.pos);
  }
}

// ---------------------------------------------------------------------------
// LZ77 matching: hash chains over 3-byte sequences.
// For each position the Pareto frontier of (length, distance) matches is
// recorded: the smallest distance achieving each length, as breakpoints
// (length strictly increasing, distance strictly increasing). A match of
// length L at distance D is only worth considering if no shorter distance
// achieves L, so the frontier is exactly what the parse needs. At most
// MAX_BP breakpoints are kept per position: the nearest ones and the
// longest, which between them cover the lengths the parse can use.
// ---------------------------------------------------------------------------
const WINDOW = 32768;
const MAX_LEN = 258;
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const MAX_CHAIN = 128;
const GOOD_LEN = 32;
const MAX_BP = 4;

function computeMatches(data) {
  const n = data.length;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n);
  const bpCount = new Uint8Array(n);
  const bpLen = new Uint16Array(n * MAX_BP);
  const bpDist = new Uint16Array(n * MAX_BP);
  // Scratch for one position's breakpoints (reused; no allocation per row).
  const tmpL = new Int32Array(MAX_BP + 1);
  const tmpD = new Int32Array(MAX_BP + 1);
  for (let i = 0; i < n; i++) {
    if (i + 2 >= n) break;
    const v = (data[i] << 16) | (data[i + 1] << 8) | data[i + 2];
    const h = (Math.imul(v, 2654435761) >>> (32 - HASH_BITS)) & (HASH_SIZE - 1);
    // Seed from the previous position's match: it guarantees a match of
    // length (previous length - 1) at the same distance here.
    let seedLen = 0;
    let seedDist = 0;
    if (i > 0 && bpCount[i - 1] > 0) {
      const pl = bpLen[(i - 1) * MAX_BP + bpCount[i - 1] - 1];
      if (pl >= 4) {
        const l = pl - 1;
        if (l >= 3 && i + l <= n) {
          seedLen = l;
          seedDist = bpDist[(i - 1) * MAX_BP + bpCount[i - 1] - 1];
        }
      }
    }
    // Breakpoints from the chain walk, in increasing distance and length.
    let tmpN = 0;
    let walkBest = 0;
    let bestLen = seedLen;
    let cand = head[h];
    let chain = bestLen >= GOOD_LEN ? MAX_CHAIN >> 2 : MAX_CHAIN;
    while (cand >= 0 && cand >= i - WINDOW && chain-- > 0) {
      if (bestLen >= MAX_LEN) break;
      // A candidate can only be a new breakpoint if it beats the best
      // length found so far at a smaller distance. Candidates nearer than
      // the seeded match are judged against the chain's own best; farther
      // ones against the seeded length too.
      const dist = i - cand;
      const threshold = dist < seedDist || seedDist === 0 ? walkBest : bestLen;
      if (threshold < MAX_LEN) {
        if (i + threshold >= n || cand + threshold >= n || data[cand + threshold] !== data[i + threshold]) {
          cand = prev[cand];
          continue;
        }
      }
      let len = 0;
      const maxLen = Math.min(MAX_LEN, n - i);
      while (len < maxLen && data[cand + len] === data[i + len]) len++;
      if (len > walkBest) {
        walkBest = len;
        if (len > bestLen) bestLen = len;
        if (len >= 3) {
          if (tmpN < MAX_BP + 1) {
            tmpL[tmpN] = len;
            tmpD[tmpN] = dist;
            tmpN++;
          } else {
            // More breakpoints than the scratch holds: keep the longest
            // (the last slot) and the nearest ones.
            tmpL[MAX_BP] = len;
            tmpD[MAX_BP] = dist;
          }
        }
        if (len >= MAX_LEN) break;
      }
      cand = prev[cand];
    }
    // Merge the seeded pair into the walk's breakpoints (both are in
    // increasing distance order; the seeded pair is inserted by distance),
    // then keep the frontier: lengths strictly increasing with distance.
    // The extremes matter most, so when there are more than the cap the
    // middle ones are dropped.
    const base = i * MAX_BP;
    let count = 0;
    let maxLen = 0;
    let inserted = seedLen < 3;
    const emit = (l, d) => {
      if (l <= maxLen) return;
      maxLen = l;
      if (count < MAX_BP) {
        bpLen[base + count] = l;
        bpDist[base + count] = d;
        count++;
      } else {
        // Over the cap: keep the longest so far in the last slot.
        bpLen[base + MAX_BP - 1] = l;
        bpDist[base + MAX_BP - 1] = d;
      }
    };
    for (let k = 0; k < tmpN; k++) {
      if (!inserted && seedDist < tmpD[k]) {
        emit(seedLen, seedDist);
        inserted = true;
      }
      emit(tmpL[k], tmpD[k]);
    }
    if (!inserted) emit(seedLen, seedDist);
    bpCount[i] = count;
    prev[i] = head[h];
    head[h] = i;
  }
  return { bpCount, bpLen, bpDist };
}

// ---------------------------------------------------------------------------
// Optimal parse: dynamic programming over positions with the given per-
// symbol costs. Returns the symbol sequence as two arrays: `sym` (literal
// 0..255, or match length 3..258) and `dist` (0 for literals).
// ---------------------------------------------------------------------------
function optimalParse(data, m, litCost, lenCost, distCost) {
  const n = data.length;
  const costs = new Float64Array(n + 1).fill(Infinity);
  const prevPos = new Int32Array(n + 1);
  const prevLen = new Uint16Array(n + 1);
  const prevDist = new Uint16Array(n + 1);
  costs[0] = 0;
  const { bpCount, bpLen, bpDist } = m;
  for (let i = 0; i < n; i++) {
    const ci = costs[i];
    if (ci === Infinity) continue;
    // Literal.
    const lit = ci + litCost[data[i]];
    if (lit < costs[i + 1]) {
      costs[i + 1] = lit;
      prevPos[i + 1] = i;
      prevLen[i + 1] = 0;
      prevDist[i + 1] = 0;
    }
    // Matches: each breakpoint owns the lengths above the previous
    // breakpoint's length, at the smallest distance achieving them. Within
    // a length-symbol range the code cost is the same, so only the longest
    // length of each range the breakpoint owns is tried.
    const count = bpCount[i];
    const base = i * MAX_BP;
    let prevL = 0;
    for (let k = 0; k < count; k++) {
      const L = bpLen[base + k];
      const D = bpDist[base + k];
      const from = prevL + 1;
      prevL = L;
      const baseCost = ci + distCost[D];
      for (let r = 0; r < LEN_RANGES.length; r++) {
        const lo = LEN_RANGES[r][0];
        const hi = LEN_RANGES[r][1];
        if (lo > L) break;
        if (hi < from) continue;
        const len = hi < L ? hi : L;
        const c = baseCost + lenCost[len];
        const j = i + len;
        if (c < costs[j]) {
          costs[j] = c;
          prevPos[j] = i;
          prevLen[j] = len;
          prevDist[j] = D;
        }
      }
    }
  }
  // Backtrack from the end into the symbol sequence.
  const sym = [];
  const dist = [];
  let j = n;
  while (j > 0) {
    const p = prevPos[j];
    const L = prevLen[j];
    if (L === 0) {
      sym.push(data[p]);
      dist.push(0);
    } else {
      sym.push(L);
      dist.push(prevDist[j]);
    }
    j = p;
  }
  sym.reverse();
  dist.reverse();
  return { sym, dist, cost: costs[n] };
}

// Costs (in bits) for one parse's Huffman code lengths.
function costsOf(litLen, distLen) {
  const litCost = new Float64Array(256);
  for (let i = 0; i < 256; i++) litCost[i] = litLen[i] > 0 ? litLen[i] : 12;
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) {
    const s = LEN_SYM[l];
    lenCost[l] = (litLen[s] > 0 ? litLen[s] : 12) + LEN_SYM_EXTRA[l];
  }
  const distCost = new Float64Array(WINDOW + 1);
  for (let d = 1; d <= WINDOW; d++) {
    const s = DIST_SYM[d];
    distCost[d] = (distLen[s] > 0 ? distLen[s] : 12) + DIST_SYM_EXTRA[d];
  }
  return { litCost, lenCost, distCost };
}

function frequenciesOf(parse) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  const { sym, dist } = parse;
  for (let k = 0; k < sym.length; k++) {
    const s = sym[k];
    if (dist[k] === 0) litFreq[s]++;
    else {
      litFreq[LEN_SYM[s]]++;
      distFreq[DIST_SYM[dist[k]]]++;
    }
  }
  litFreq[256]++; // end of block
  if (distFreq.every((f) => f === 0)) distFreq[0] = 1; // a distance code must exist
  return { litFreq, distFreq };
}

// ---------------------------------------------------------------------------
// Encoding one parse as a single block, dynamic or fixed Huffman.
// ---------------------------------------------------------------------------
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// Encode one symbol slice as one block (dynamic or fixed Huffman, whichever
// is smaller); `isFinal` marks the last block of the stream. Returns the
// block's bytes.

function encodeDynamic(parse, litLen, distLen, w, isFinal = true) {
  // Trim the alphabets: HLIT and HDIST count the symbols up to the last
  // one with a nonzero code length.
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLen[i] > 0) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 1; i--) if (distLen[i] > 0) { hdist = i + 1; break; }
  // RLE-encode the two alphabets' code lengths into code-length symbols.
  const lens = new Uint8Array(hlit + hdist);
  lens.set(litLen.subarray(0, hlit), 0);
  lens.set(distLen.subarray(0, hdist), hlit);
  const clSyms = [];
  const clExtra = [];
  let i = 0;
  while (i < lens.length) {
    const v = lens[i];
    let run = 1;
    while (i + run < lens.length && lens[i + run] === v) run++;
    let left = run;
    if (v === 0) {
      while (left >= 11) {
        const take = Math.min(left, 138);
        clSyms.push(18);
        clExtra.push(take - 11);
        left -= take;
      }
      if (left >= 3) {
        clSyms.push(17);
        clExtra.push(left - 3);
        left = 0;
      }
      while (left-- > 0) {
        clSyms.push(0);
        clExtra.push(0);
      }
    } else {
      clSyms.push(v);
      clExtra.push(0);
      left--;
      while (left >= 3) {
        const take = Math.min(left, 6);
        clSyms.push(16);
        clExtra.push(take - 3);
        left -= take;
      }
      while (left-- > 0) {
        clSyms.push(v);
        clExtra.push(0);
      }
    }
    i += run;
  }
  const clFreq = new Uint32Array(19);
  for (const s of clSyms) clFreq[s]++;
  const clLen = buildLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  const { codes: clCodes, lengths: clLens } = canonicalCodes(clLen);
  const { codes: litCodes } = canonicalCodes(litLen);
  const { codes: distCodes } = canonicalCodes(distLen);

  w.write(isFinal ? 1 : 0, 1); // BFINAL
  w.write(2, 2); // BTYPE = dynamic
  w.write(hlit - 257, 5);
  w.write(hdist - 1, 5);
  w.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.write(clLen[CL_ORDER[k]], 3);
  for (let k = 0; k < clSyms.length; k++) {
    const s = clSyms[k];
    w.writeCode(clCodes[s], clLens[s]);
    if (s === 16) w.write(clExtra[k], 2);
    else if (s === 17) w.write(clExtra[k], 3);
    else if (s === 18) w.write(clExtra[k], 7);
  }
  const { sym, dist } = parse;
  for (let k = 0; k < sym.length; k++) {
    if (dist[k] === 0) {
      w.writeCode(litCodes[sym[k]], litLen[sym[k]]);
    } else {
      const l = sym[k];
      const ls = LEN_SYM[l];
      w.writeCode(litCodes[ls], litLen[ls]);
      const le = LEN_SYM_EXTRA[l];
      if (le > 0) w.write(l - LEN_BASE[ls - 257], le);
      const d = dist[k];
      const ds = DIST_SYM[d];
      w.writeCode(distCodes[ds], distLen[ds]);
      const de = DIST_SYM_EXTRA[d];
      if (de > 0) w.write(d - DIST_BASE[ds], de);
    }
  }
  w.writeCode(litCodes[256], litLen[256]); // end of block
}

function encodeFixed(parse, w, isFinal = true) {
  const { codes: litCodes } = canonicalCodes(FIXED_LIT_LEN);
  const { codes: distCodes } = canonicalCodes(FIXED_DIST_LEN);
  w.write(isFinal ? 1 : 0, 1); // BFINAL
  w.write(1, 2); // BTYPE = fixed
  const { sym, dist } = parse;
  for (let k = 0; k < sym.length; k++) {
    if (dist[k] === 0) {
      w.writeCode(litCodes[sym[k]], FIXED_LIT_LEN[sym[k]]);
    } else {
      const l = sym[k];
      const ls = LEN_SYM[l];
      w.writeCode(litCodes[ls], FIXED_LIT_LEN[ls]);
      const le = LEN_SYM_EXTRA[l];
      if (le > 0) w.write(l - LEN_BASE[ls - 257], le);
      const d = dist[k];
      const ds = DIST_SYM[d];
      w.writeCode(distCodes[ds], FIXED_DIST_LEN[ds]);
      const de = DIST_SYM_EXTRA[d];
      if (de > 0) w.write(d - DIST_BASE[ds], de);
    }
  }
  w.writeCode(litCodes[256], FIXED_LIT_LEN[256]);
}

// Encode a parse as several blocks, split at row boundaries (`rowLen` bytes
// a row): each block gets its own dynamic Huffman tables, which adapts them
// to the image's regions. `K` is the number of blocks; the split points are
// the first symbol boundaries at or after each K-th of the rows. The blocks
// share one bit stream (DEFLATE blocks do not start on a byte boundary).
function encodeSplit(parse, dataLen, rowLen, K, capacity) {
  const { sym, dist } = parse;
  const pos = new Int32Array(sym.length + 1);
  for (let k = 0; k < sym.length; k++) pos[k + 1] = pos[k] + (dist[k] === 0 ? 1 : sym[k]);
  const rows = Math.floor(dataLen / rowLen);
  const bounds = [];
  for (let b = 1; b < K; b++) {
    const targetByte = Math.floor((b * rows) / K) * rowLen;
    let lo = 0;
    let hi = sym.length;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (pos[mid] < targetByte) lo = mid + 1;
      else hi = mid;
    }
    if (lo > 0 && lo < sym.length) bounds.push(lo);
  }
  const parts = [...bounds, sym.length];
  const w = new BitWriter(capacity);
  let start = 0;
  for (let p = 0; p < parts.length; p++) {
    const end = parts[p];
    if (end <= start) continue;
    const sub = { sym: sym.slice(start, end), dist: dist.slice(start, end) };
    const f = frequenciesOf(sub);
    encodeDynamic(sub, buildLengths(f.litFreq, 15), buildLengths(f.distFreq, 15), w, p === parts.length - 1);
    start = end;
  }
  return w.finish();
}

// ---------------------------------------------------------------------------
// Public entry: the zlib stream of `data`.
// ---------------------------------------------------------------------------
export function deflateZlib(data, rowLen = 0) {
  const m = computeMatches(data);
  // Parse 1: fixed-Huffman costs.
  const fixedCosts = costsOf(FIXED_LIT_LEN, FIXED_DIST_LEN);
  const parse1 = optimalParse(data, m, fixedCosts.litCost, fixedCosts.lenCost, fixedCosts.distCost);
  const { litFreq, distFreq } = frequenciesOf(parse1);
  const litLen = buildLengths(litFreq, 15);
  const distLen = buildLengths(distFreq, 15);
  // Parse 2: dynamic costs from parse 1.
  const dynCosts = costsOf(litLen, distLen);
  const parse2 = optimalParse(data, m, dynCosts.litCost, dynCosts.lenCost, dynCosts.distCost);
  // Encode the better parse: parse 2 dynamic, parse 2 fixed, parse 1 dynamic,
  // and parse 2 split into row-aligned blocks (each with its own tables).
  let best = null;
  const tries = [];
  {
    const f2 = frequenciesOf(parse2);
    const w = new BitWriter(data.length + 1024);
    encodeDynamic(parse2, buildLengths(f2.litFreq, 15), buildLengths(f2.distFreq, 15), w);
    tries.push(w.finish());
  }
  {
    const w = new BitWriter(data.length + 1024);
    encodeFixed(parse2, w);
    tries.push(w.finish());
  }
  {
    const w = new BitWriter(data.length + 1024);
    encodeDynamic(parse1, litLen, distLen, w);
    tries.push(w.finish());
  }
  if (rowLen > 0) {
    for (const K of [2, 4, 8, 16]) tries.push(encodeSplit(parse2, data.length, rowLen, K, data.length + 1024));
  }
  for (const t of tries) if (best === null || t.length < best.length) best = t;
  // zlib wrapper: header for 32K window, level 9, then adler-32.
  const out = new Uint8Array(2 + best.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(best, 2);
  const adler = adler32(data);
  out[2 + best.length] = (adler >>> 24) & 0xff;
  out[3 + best.length] = (adler >>> 16) & 0xff;
  out[4 + best.length] = (adler >>> 8) & 0xff;
  out[5 + best.length] = adler & 0xff;
  return out;
}
