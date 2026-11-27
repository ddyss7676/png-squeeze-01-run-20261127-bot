// PNG squeezer: writes each screenshot again as the smallest lossless PNG it can.
// Per instance: decode to RGBA, screen every lossless colour form (palette
// orderings, grey, RGB/RGBA, tRNS key) with zlib, choose PNG filters strip by
// strip judged by real compression against the bytes already written, refine
// palette rows with a windowed flip search, then compress with an
// optimal-parsing DEFLATE written here (binary-tree LZ77, shortest-path parse,
// length-limited Huffman, searched block splitting). Every budget depends
// only on input size, never on the clock, so two runs are byte-identical.
import { copyFileSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const MAX_ANSWER = 4194304;

// ---------- checksums ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------- PNG decode (bit depth 8, colour types 0/2/3/4/6) ----------
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decodePng(bytes) {
  if (bytes.length < 8 || bytes[0] !== 137 || bytes[1] !== 80 || bytes[2] !== 78 || bytes[3] !== 71) throw new Error('bad signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, header = null, palette = null, trns = null;
  const idat = [];
  while (at + 12 <= bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { w: dv.getUint32(0), h: dv.getUint32(4), ct: data[9] };
      if (data[8] !== 8 || data[12] !== 0 || !(header.ct in CHANNELS)) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  if (!header || idat.length === 0) throw new Error('incomplete PNG');
  const { w, h, ct } = header;
  const bpp = CHANNELS[ct];
  const stride = w * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat.map((d) => Buffer.from(d.buffer, d.byteOffset, d.length))));
  if (raw.length !== h * (stride + 1)) throw new Error('inflated size mismatch');
  const samples = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    else if (ft === 4) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + paeth(i >= bpp ? samples[o + i - bpp] : 0, y > 0 ? samples[p + i] : 0, y > 0 && i >= bpp ? samples[p + i - bpp] : 0);
    else throw new Error('bad filter');
  }
  const n = w * h;
  const rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(samples);
  else if (ct === 2) {
    const key = trns ? (trns[1] << 16) | (trns[3] << 8) | trns[5] : -1;
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (ct === 0) {
    const key = trns ? trns[1] : -1;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (ct === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = palette[e * 3]; rgba[d + 1] = palette[e * 3 + 1]; rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns && e < trns.length ? trns[e] : 255;
    }
  }
  return { w, h, rgba };
}

// ---------- PNG encode ----------
function pngOf(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function pngOfForm(w, h, form, zlibStream) {
  const ihdr = new Uint8Array(13);
  const v = new DataView(ihdr.buffer);
  v.setUint32(0, w); v.setUint32(4, h);
  ihdr[8] = 8; ihdr[9] = form.ct;
  const chunks = [['IHDR', ihdr]];
  if (form.plte) chunks.push(['PLTE', form.plte]);
  if (form.trns) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', zlibStream]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------- colour forms ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let grey = true, opaque = true, many = false;
  const counts = new Map();
  const firstSeen = [];
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || g !== b) grey = false;
    if (!many) {
      const word = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      const k = counts.get(word);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else { counts.set(word, 1); firstSeen.push(word); }
      } else counts.set(word, k + 1);
    }
  }
  return { grey, opaque, colours: many ? null : counts, firstSeen };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function paletteForm(rgba, colours, order, firstSeen) {
  const entries = [];
  for (const [word, count] of colours) {
    entries.push({ word, count, r: (word >>> 24) & 255, g: (word >>> 16) & 255, b: (word >>> 8) & 255, a: word & 255 });
  }
  const seenAt = new Map(firstSeen.map((w, i) => [w, i]));
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  entries.sort((x, y) => {
    const tx = x.a === 255 ? 1 : 0, ty = y.a === 255 ? 1 : 0;
    if (tx !== ty) return tx - ty;
    if (tx === 0 && x.a !== y.a) return x.a - y.a;
    let d = 0;
    if (order === 'count') d = y.count - x.count;
    else if (order === 'luminance') d = lum(x) - lum(y);
    else d = seenAt.get(x.word) - seenAt.get(y.word);
    return d || (x.word < y.word ? -1 : 1);
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const samples = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    samples[i] = index.get(((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0);
  }
  return { ct: 3, bpp: 1, samples, plte, trns, overhead: 12 + plte.length + (trns ? 12 + trns.length : 0) };
}
function channelForm(rgba, grey, opaque) {
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, (key >>> 16) & 255, 0, (key >>> 8) & 255, 0, key & 255);
  }
  const bpp = CHANNELS[ct];
  const n = rgba.length >>> 2;
  let samples;
  if (ct === 6) samples = rgba;
  else {
    samples = new Uint8Array(n * bpp);
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += bpp) {
      if (ct === 0) samples[s] = rgba[d];
      else if (ct === 4) { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 3]; }
      else { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 1]; samples[s + 2] = rgba[d + 2]; }
    }
  }
  return { ct, bpp, samples, plte: null, trns, overhead: trns ? 12 + trns.length : 0 };
}
function formsOf(rgba, info) {
  const forms = [];
  if (info.colours !== null) {
    for (const order of ['count', 'luminance', 'seen']) forms.push(paletteForm(rgba, info.colours, order, info.firstSeen));
    if (!info.grey) return forms;
  }
  forms.push(channelForm(rgba, info.grey, info.opaque));
  return forms;
}

// ---------- filtering ----------
function filterRowInto(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) out[i] = cur[i] - paeth(i >= bpp ? cur[i - bpp] : 0, prev === null ? 0 : prev[i], prev !== null && i >= bpp ? prev[i - bpp] : 0);
}
const CLOG = (() => {
  const t = new Float64Array(8192);
  for (let i = 2; i < t.length; i++) t[i] = i * Math.log2(i);
  return t;
})();
function rowChoices(samples, w, h, bpp, kind) {
  const stride = w * bpp;
  const choice = new Uint8Array(h);
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const hist = new Int32Array(256);
  for (let y = 0; y < h; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    let best = -Infinity, type = 0;
    for (let t = 0; t < 5; t++) {
      filterRowInto(t, cur, prev, bpp, trials[t]);
      let score;
      if (kind === 'minsum') {
        let s = 0; const row = trials[t];
        for (let i = 0; i < stride; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
        score = -s;
      } else {
        hist.fill(0); const row = trials[t];
        for (let i = 0; i < stride; i++) hist[row[i]]++;
        let s = 0;
        for (let i = 0; i < 256; i++) if (hist[i] > 1) s += CLOG[hist[i]];
        score = s;
      }
      if (score > best) { best = score; type = t; }
    }
    choice[y] = type;
  }
  return choice;
}
function makeRaw(samples, w, h, bpp, strategy) {
  const stride = w * bpp;
  const raw = new Uint8Array(h * (stride + 1));
  const choices = typeof strategy === 'number' ? null : rowChoices(samples, w, h, bpp, strategy);
  for (let y = 0; y < h; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const type = typeof strategy === 'number' ? strategy : choices[y];
    raw[at] = type;
    filterRowInto(type, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
  }
  return raw;
}
// Choose filters strip by strip: each strip tries fixed filters, the two
// per-row heuristics and (for palettes) a context-aware per-row search, and
// keeps whichever segment compresses smallest after the bytes already chosen.
function stripSelect(form, w, h) {
  const stripH = 24;
  const { samples, bpp } = form;
  const stride = w * bpp;
  const rowLen = stride + 1;
  const chosen = new Uint8Array(h * rowLen);
  const minsumChoice = rowChoices(samples, w, h, bpp, 'minsum');
  const entropyChoice = rowChoices(samples, w, h, bpp, 'entropy');
  const seg = new Uint8Array(stripH * rowLen);
  const trial = new Uint8Array(rowLen);
  const buildSeg = (y0, y1, pick) => {
    for (let y = y0; y < y1; y++) {
      const t = pick(y);
      const cur = samples.subarray(y * stride, (y + 1) * stride);
      const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
      seg[(y - y0) * rowLen] = t;
      filterRowInto(t, cur, prev, bpp, seg.subarray((y - y0) * rowLen + 1, (y - y0 + 1) * rowLen));
    }
    return seg.subarray(0, (y1 - y0) * rowLen);
  };
  for (let y0 = 0; y0 < h; y0 += stripH) {
    const y1 = Math.min(h, y0 + stripH);
    const startByte = y0 * rowLen;
    const dict = chosen.subarray(Math.max(0, startByte - 32768), startByte);
    const judge = (segment) => dict.length === 0
      ? deflateSync(segment, { level: 6, memLevel: 9 }).length
      : deflateSync(segment, { level: 6, memLevel: 9, dictionary: dict }).length;
    let bestSeg = null, bestCost = Infinity;
    const consider = (segment) => {
      const cost = judge(segment);
      if (cost < bestCost) { bestCost = cost; bestSeg = segment.slice(); }
    };
    for (let t = 0; t < 5; t++) consider(buildSeg(y0, y1, () => t));
    consider(buildSeg(y0, y1, (y) => minsumChoice[y]));
    consider(buildSeg(y0, y1, (y) => entropyChoice[y]));
    {
      const local = new Uint8Array((y1 - y0) * rowLen);
      for (let y = y0; y < y1; y++) {
        const cur = samples.subarray(y * stride, (y + 1) * stride);
        const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
        const at = (y - y0) * rowLen;
        const ctxLen = Math.min(32768, startByte + at);
        const ctx = new Uint8Array(ctxLen);
        const combinedStart = startByte + at - ctxLen;
        if (combinedStart < startByte) {
          ctx.set(chosen.subarray(combinedStart, startByte), 0);
          if (at > 0) ctx.set(local.subarray(0, at), startByte - combinedStart);
        } else if (at > 0) {
          ctx.set(local.subarray(combinedStart - startByte, at), 0);
        }
        let bt = 0, bc = Infinity;
        for (let t = 0; t < 5; t++) {
          trial[0] = t;
          filterRowInto(t, cur, prev, bpp, trial.subarray(1));
          const cost = ctx.length === 0
            ? deflateSync(trial, { level: 6, memLevel: 9 }).length
            : deflateSync(trial, { level: 6, memLevel: 9, dictionary: ctx }).length;
          if (cost < bc) { bc = cost; bt = t; }
        }
        trial[0] = bt;
        filterRowInto(bt, cur, prev, bpp, trial.subarray(1));
        local.set(trial, at);
      }
      consider(local);
    }
    chosen.set(bestSeg, startByte);
  }
  return chosen;
}
// Windowed flip search for palette rows: keep the filter whose row makes the
// surrounding rows compress smallest against the preceding context.
function flipRefine(raw, samples, w, h, bpp) {
  const stride = w * bpp;
  const rowLen = stride + 1;
  const out = raw.slice();
  const trial = new Uint8Array(rowLen);
  for (let pass = 0; pass < 2; pass++) {
    let changed = 0;
    for (let y = 0; y < h; y++) {
      const cur = samples.subarray(y * stride, (y + 1) * stride);
      const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
      const rowStart = y * rowLen;
      const winStart = Math.max(0, y - 6) * rowLen;
      const winEnd = Math.min(h, y + 7) * rowLen;
      const dict = out.subarray(Math.max(0, winStart - 32768), winStart);
      const seg = new Uint8Array(winEnd - winStart);
      seg.set(out.subarray(winStart, winEnd), 0);
      let bestType = out[rowStart], bestCost = Infinity;
      for (let t = 0; t < 5; t++) {
        trial[0] = t;
        filterRowInto(t, cur, prev, bpp, trial.subarray(1));
        seg.set(trial, rowStart - winStart);
        const cost = dict.length === 0
          ? deflateSync(seg, { level: 6, memLevel: 9 }).length
          : deflateSync(seg, { level: 6, memLevel: 9, dictionary: dict }).length;
        if (cost < bestCost) { bestCost = cost; bestType = t; }
      }
      if (bestType !== out[rowStart]) {
        trial[0] = bestType;
        filterRowInto(bestType, cur, prev, bpp, trial.subarray(1));
        out.set(trial, rowStart);
        changed++;
      }
    }
    if (changed === 0) break;
  }
  return out;
}

// ---------- optimal DEFLATE ----------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_SYM = new Int32Array(259);
const LEN_SYM_EXTRA = new Int32Array(259);
for (let s = 0; s < 29; s++) {
  const end = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
  for (let l = LEN_BASE[s]; l <= end; l++) { LEN_SYM[l] = 257 + s; LEN_SYM_EXTRA[l] = LEN_EXTRA[s]; }
}
const DIST_SYM = new Int32Array(32769);
const DIST_SYM_EXTRA = new Int32Array(32769);
for (let s = 0; s < 30; s++) {
  const end = s === 29 ? 32768 : DIST_BASE[s + 1] - 1;
  for (let d = DIST_BASE[s]; d <= end; d++) { DIST_SYM[d] = s; DIST_SYM_EXTRA[d] = DIST_EXTRA[s]; }
}
// Match lengths worth trying: every short length, then the top of each
// length-symbol band (same bit cost, more bytes covered).
const LEN_CANDIDATES = (() => {
  const out = [];
  for (let l = 3; l <= 258; l++) if (l <= 24 || l === 258 || LEN_SYM[l] !== LEN_SYM[l + 1]) out.push(l);
  return out;
})();

// Binary-tree LZ77: each position is spliced into its hash bucket's search
// tree, recording the longest match plus the nearest distance reaching each
// length threshold (a small Pareto frontier for the parse below).
function findMatches(data) {
  const maxDepth = 40;
  const n = data.length;
  const fLen = new Uint16Array(n * 8);
  const fDist = new Uint16Array(n * 8);
  const fCount = new Uint8Array(n);
  const THRESH = [3, 6, 10, 16, 24, 32, 48, 64, 96, 128];
  const dT = new Int32Array(THRESH.length);
  const lT = new Int32Array(THRESH.length);
  const HSIZE = 32768, HMASK = HSIZE - 1;
  const roots = new Int32Array(HSIZE).fill(-1);
  const left = new Int32Array(n).fill(-1);
  const right = new Int32Array(n).fill(-1);
  const padded = new Uint8Array(n + 8);
  padded.set(data);
  const dv = new DataView(padded.buffer, 0, n + 8);
  for (let i = 0; i < n; i++) {
    if (i + 2 >= n) continue;
    const h = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & HMASK;
    const maxLen = Math.min(258, n - i);
    let bl = 0, bd = 0;
    dT.fill(0); lT.fill(0);
    let cur = roots[h];
    left[i] = -1; right[i] = -1;
    let lNode = i, lSide = 0;
    let rNode = i, rSide = 1;
    let depth = 0, len0 = 0, len1 = 0;
    while (cur >= 0) {
      const dist = i - cur;
      if (dist > 32768) break;
      let l = len0 < len1 ? len0 : len1;
      if (l > maxLen) l = maxLen;
      while (l + 4 <= maxLen && dv.getUint32(cur + l, true) === dv.getUint32(i + l, true)) l += 4;
      while (l < maxLen && data[cur + l] === data[i + l]) l++;
      if (l >= 3) {
        for (let k = 0; k < THRESH.length; k++) {
          if (l >= THRESH[k] && (dT[k] === 0 || dist < dT[k])) { dT[k] = dist; lT[k] = l; }
        }
        if (l > bl) { bl = l; bd = dist; }
      }
      depth++;
      if (depth >= maxDepth) break;
      const goLeft = i + l < n && data[i + l] < data[cur + l];
      if (goLeft) {
        len1 = l;
        if (rSide === 1) right[rNode] = cur; else left[rNode] = cur;
        rNode = cur; rSide = 0;
        cur = left[cur];
      } else {
        len0 = l;
        if (lSide === 0) left[lNode] = cur; else right[lNode] = cur;
        lNode = cur; lSide = 1;
        cur = right[cur];
      }
    }
    if (lSide === 0) left[lNode] = -1; else right[lNode] = -1;
    if (rSide === 1) right[rNode] = -1; else left[rNode] = -1;
    roots[h] = i;
    if (bl >= 3) {
      let c = 0;
      fLen[i * 8 + c] = bl; fDist[i * 8 + c] = bd; c++;
      for (let k = 0; k < THRESH.length && c < 8; k++) {
        if (dT[k] === 0) continue;
        let dup = false;
        for (let j = 0; j < c; j++) if (fDist[i * 8 + j] === dT[k]) { dup = true; break; }
        if (!dup) { fLen[i * 8 + c] = lT[k]; fDist[i * 8 + c] = dT[k]; c++; }
      }
      fCount[i] = c;
    }
  }
  return { fLen, fDist, fCount };
}

const pairL = new Int32Array(8);
const pairDc = new Int32Array(8);
// Shortest-path parse of data[start, end) under the given symbol costs.
function parseRange(data, matches, litCost, distCostArr, start, end) {
  const INF = 1 << 30;
  const size = end - start;
  const dp = new Int32Array(size + 1).fill(INF);
  const choiceLen = new Uint16Array(size + 1);
  const choiceDist = new Uint16Array(size + 1);
  const lenCost = new Int32Array(259);
  for (let l = 3; l <= 258; l++) lenCost[l] = litCost[LEN_SYM[l]] + LEN_SYM_EXTRA[l];
  dp[0] = 0;
  const { fLen, fDist, fCount } = matches;
  for (let i = start; i < end; i++) {
    const base = dp[i - start];
    if (base === INF) continue;
    const litTotal = base + litCost[data[i]];
    if (litTotal < dp[i - start + 1]) { dp[i - start + 1] = litTotal; choiceLen[i - start + 1] = 0; choiceDist[i - start + 1] = 0; }
    const fc = fCount[i];
    const room = end - i;
    for (let k = 0; k < fc; k++) {
      pairL[k] = fLen[i * 8 + k] < room ? fLen[i * 8 + k] : room;
      pairDc[k] = distCostArr[fDist[i * 8 + k]];
    }
    for (let k = 0; k < fc; k++) {
      const L = pairL[k];
      if (L < 3) continue;
      const dc = pairDc[k];
      let dominated = false;
      for (let j = 0; j < fc; j++) {
        if (j !== k && pairL[j] >= L && pairDc[j] <= dc) { dominated = true; break; }
      }
      if (dominated) continue;
      for (let j = 0; j < LEN_CANDIDATES.length; j++) {
        const l = LEN_CANDIDATES[j];
        if (l > L) break;
        const total = base + lenCost[l] + dc;
        if (total < dp[i - start + l]) { dp[i - start + l] = total; choiceLen[i - start + l] = l; choiceDist[i - start + l] = fDist[i * 8 + k]; }
      }
      if (L > 24) {
        const total = base + lenCost[L] + dc;
        if (total < dp[i - start + L]) { dp[i - start + L] = total; choiceLen[i - start + L] = L; choiceDist[i - start + L] = fDist[i * 8 + k]; }
      }
    }
  }
  const kinds = [], symA = [], symB = [], symPos = [];
  const stack = [];
  let at = end;
  while (at > start) {
    const l = choiceLen[at - start];
    if (l === 0) { stack.push([0, data[at - 1], 0, at - 1]); at -= 1; }
    else { stack.push([1, l, choiceDist[at - start], at - l]); at -= l; }
  }
  for (let i = stack.length - 1; i >= 0; i--) { kinds.push(stack[i][0]); symA.push(stack[i][1]); symB.push(stack[i][2]); symPos.push(stack[i][3]); }
  return { kinds, symA, symB, symPos, count: kinds.length };
}

// Length-limited Huffman code lengths by the package-merge method.
function huffmanLengths(freq, maxBits) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  const items = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) items.push(i);
  if (items.length === 0) return lens;
  if (items.length === 1) { lens[items[0]] = 1; return lens; }
  items.sort((a, b) => freq[a] - freq[b] || a - b);
  const leaves = items.map((s) => ({ w: freq[s], sym: s, left: null, right: null }));
  let level = leaves;
  for (let depth = 2; depth <= maxBits; depth++) {
    const packaged = [];
    for (let i = 0; i + 1 < level.length; i += 2) {
      packaged.push({ w: level[i].w + level[i + 1].w, sym: -1, left: level[i], right: level[i + 1] });
    }
    const merged = [];
    let a = 0, b = 0;
    while (a < leaves.length || b < packaged.length) {
      if (b >= packaged.length || (a < leaves.length && leaves[a].w <= packaged[b].w)) merged.push(leaves[a++]);
      else merged.push(packaged[b++]);
    }
    level = merged;
  }
  const take = Math.min(level.length, 2 * items.length - 2);
  const count = (node) => {
    if (node.sym >= 0) { lens[node.sym]++; return; }
    count(node.left); count(node.right);
  };
  for (let i = 0; i < take; i++) count(level[i]);
  return lens;
}
function ensureUsable(freq, lens) {
  // DEFLATE needs a complete code; a lone used symbol gets a dummy partner.
  let used = 0, lastUsed = -1;
  for (let i = 0; i < freq.length; i++) if (freq[i] > 0) { used++; lastUsed = i; }
  if (used === 1) {
    const dummy = lastUsed === 0 ? 1 : 0;
    lens[dummy] = 1;
    lens[lastUsed] = 1;
  } else if (used === 0) {
    lens[0] = 1; lens[1] = 1;
  }
  return lens;
}
function canonicalCodes(lens) {
  const blCount = new Int32Array(16);
  for (let i = 0; i < lens.length; i++) if (lens[i] > 0) blCount[lens[i]]++;
  const next = new Int32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    next[bits] = code;
  }
  const codes = new Int32Array(lens.length);
  for (let i = 0; i < lens.length; i++) {
    if (lens[i] === 0) continue;
    const c = next[lens[i]]++;
    let rev = 0;
    for (let k = 0; k < lens[i]; k++) rev = (rev << 1) | ((c >>> k) & 1);
    codes[i] = rev;
  }
  return codes;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function rleHeader(seq) {
  const syms = [];
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const c = Math.min(138, left); syms.push([18, c - 11, 7]); left -= c; }
      if (left >= 3) { syms.push([17, left - 3, 3]); left = 0; }
      while (left > 0) { syms.push([0, 0, 0]); left--; }
    } else {
      syms.push([v, 0, 0]);
      let left = run - 1;
      while (left >= 3) { const c = Math.min(6, left); syms.push([16, c - 3, 2]); left -= c; }
      while (left > 0) { syms.push([v, 0, 0]); left--; }
    }
    i += run;
  }
  return syms;
}
// Cheapest run-length encoding of the header sequence under given code costs.
function rleHeaderDP(seq, clLens) {
  const n = seq.length;
  const cost = (s) => (clLens[s] === 0 ? 12 : clLens[s]);
  const dp = new Float64Array(n + 1).fill(Infinity);
  const choice = new Array(n + 1).fill(null);
  dp[n] = 0;
  for (let i = n - 1; i >= 0; i--) {
    let best = cost(seq[i]) + dp[i + 1];
    let pick = [seq[i], 0, 0, 1];
    if (i > 0 && seq[i] === seq[i - 1]) {
      let run = 0;
      while (i + run < n && seq[i + run] === seq[i] && run < 6) run++;
      for (let c = 3; c <= run; c++) {
        const t = cost(16) + 2 + dp[i + c];
        if (t < best) { best = t; pick = [16, c - 3, 2, c]; }
      }
    }
    if (seq[i] === 0) {
      let run = 0;
      while (i + run < n && seq[i + run] === 0 && run < 138) run++;
      for (let c = 3; c <= Math.min(run, 10); c++) {
        const t = cost(17) + 3 + dp[i + c];
        if (t < best) { best = t; pick = [17, c - 3, 3, c]; }
      }
      for (let c = 11; c <= run; c++) {
        const t = cost(18) + 7 + dp[i + c];
        if (t < best) { best = t; pick = [18, c - 11, 7, c]; }
      }
    }
    dp[i] = best;
    choice[i] = pick;
  }
  const syms = [];
  let i = 0;
  while (i < n) {
    const [s, ev, eb, c] = choice[i];
    syms.push([s, ev, eb]);
    i += c;
  }
  return syms;
}
function blockPlan(parse, from, to) {
  const litFreq = new Int32Array(288);
  const distFreq = new Int32Array(32);
  for (let s = from; s < to; s++) {
    if (parse.kinds[s] === 0) litFreq[parse.symA[s]]++;
    else { litFreq[LEN_SYM[parse.symA[s]]]++; distFreq[DIST_SYM[parse.symB[s]]]++; }
  }
  litFreq[256]++;
  const litLens = ensureUsable(litFreq, huffmanLengths(litFreq, 15));
  const distLens = ensureUsable(distFreq, huffmanLengths(distFreq, 15));
  let hlit = 288;
  while (hlit > 257 && litLens[hlit - 1] === 0) hlit--;
  let hdist = 32;
  while (hdist > 1 && distLens[hdist - 1] === 0) hdist--;
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLens[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLens[i]);
  let rle = rleHeader(seq);
  let clLens = null;
  for (let it = 0; it < 3; it++) {
    const clFreq = new Int32Array(19);
    for (const [s] of rle) clFreq[s]++;
    clLens = ensureUsable(clFreq, huffmanLengths(clFreq, 7));
    const next = rleHeaderDP(seq, clLens);
    const same = next.length === rle.length && next.every((s, i) => s[0] === rle[i][0] && s[1] === rle[i][1]);
    rle = next;
    if (same) break;
  }
  {
    const clFreq = new Int32Array(19);
    for (const [s] of rle) clFreq[s]++;
    clLens = ensureUsable(clFreq, huffmanLengths(clFreq, 7));
  }
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  let dynBits = 3 + 5 + 5 + 4 + 3 * hclen;
  for (const [s, , eb] of rle) dynBits += clLens[s] + eb;
  let staticBits = 3;
  for (let s = from; s < to; s++) {
    if (parse.kinds[s] === 0) {
      const b = parse.symA[s];
      dynBits += litLens[b];
      staticBits += b < 144 ? 8 : 9;
    } else {
      const ls = LEN_SYM[parse.symA[s]], ds = DIST_SYM[parse.symB[s]];
      dynBits += litLens[ls] + LEN_SYM_EXTRA[parse.symA[s]] + distLens[ds] + DIST_SYM_EXTRA[parse.symB[s]];
      staticBits += (ls < 280 ? 7 : 8) + LEN_SYM_EXTRA[parse.symA[s]] + 5 + DIST_SYM_EXTRA[parse.symB[s]];
    }
  }
  dynBits += litLens[256];
  staticBits += 7;
  return { litLens, distLens, hlit, hdist, hclen, rle, clLens, dynBits, staticBits };
}

class BitWriter {
  constructor() {
    this.buf = new Uint8Array(1 << 20);
    this.bytePos = 0;
    this.bitBuf = 0;
    this.bitCnt = 0;
  }
  grow(need) {
    if (this.bytePos + need <= this.buf.length) return;
    const next = new Uint8Array(Math.max(this.buf.length * 2, this.bytePos + need));
    next.set(this.buf.subarray(0, this.bytePos));
    this.buf = next;
  }
  write(value, bits) {
    this.bitBuf += value * (2 ** this.bitCnt);
    this.bitCnt += bits;
    while (this.bitCnt >= 8) {
      this.grow(1);
      this.buf[this.bytePos++] = this.bitBuf % 256;
      this.bitBuf = Math.floor(this.bitBuf / 256);
      this.bitCnt -= 8;
    }
  }
  align() {
    if (this.bitCnt > 0) {
      this.grow(1);
      this.buf[this.bytePos++] = this.bitBuf % 256;
      this.bitBuf = 0;
      this.bitCnt = 0;
    }
  }
  bytes() {
    this.align();
    return this.buf.slice(0, this.bytePos);
  }
}

const blockBitsCache = new Map();
function blockBitsOf(parse, from, to) {
  const key = from * 4194304 + to;
  let v = blockBitsCache.get(key);
  if (v === undefined) {
    const plan = blockPlan(parse, from, to);
    v = Math.min(plan.dynBits, plan.staticBits);
    blockBitsCache.set(key, v);
  }
  return v;
}
// Local search over block boundaries: shift, delete and insert splits while
// the exact total bit cost falls.
function splitSearch(parse) {
  blockBitsCache.clear();
  let bounds = [0];
  let nextSplit = 65536;
  for (let s = 0; s < parse.count; s++) if (parse.symPos[s] >= nextSplit) { bounds.push(s); nextSplit += 65536; }
  bounds.push(parse.count);
  const total = (bs) => { let t = 0; for (let b = 0; b + 1 < bs.length; b++) t += blockBitsOf(parse, bs[b], bs[b + 1]); return t; };
  let best = total(bounds);
  for (let pass = 0; pass < 4; pass++) {
    let improved = false;
    for (let b = 1; b + 1 < bounds.length; b++) {
      for (const delta of [-256, -64, 64, 256]) {
        const cand = bounds.slice();
        cand[b] += delta;
        if (cand[b] <= cand[b - 1] || cand[b] >= cand[b + 1]) continue;
        const t = total(cand);
        if (t < best) { best = t; bounds = cand; improved = true; }
      }
      const cand = bounds.slice();
      cand.splice(b, 1);
      const t = total(cand);
      if (t < best) { best = t; bounds = cand; improved = true; b--; }
    }
    for (let b = 0; b + 1 < bounds.length; b++) {
      const mid = (bounds[b] + bounds[b + 1]) >> 1;
      if (mid <= bounds[b] || mid >= bounds[b + 1]) continue;
      const cand = bounds.slice();
      cand.splice(b + 1, 0, mid);
      const t = total(cand);
      if (t < best) { best = t; bounds = cand; improved = true; }
    }
    if (!improved) break;
  }
  return bounds;
}
function emitWithBounds(data, parse, bounds) {
  const bw = new BitWriter();
  for (let b = 0; b + 1 < bounds.length; b++) {
    const from = bounds[b], to = bounds[b + 1];
    if (to === from) continue;
    const last = b + 2 === bounds.length ? 1 : 0;
    const plan = blockPlan(parse, from, to);
    const rawStart = parse.symPos[from];
    const rawEnd = to < parse.count ? parse.symPos[to] : data.length;
    const storedBits = 3 + ((8 - ((bw.bitCnt + 3) % 8)) % 8) + 32 + (rawEnd - rawStart) * 8;
    if (storedBits < plan.dynBits && storedBits < plan.staticBits && rawEnd - rawStart <= 65535) {
      bw.write(last, 1); bw.write(0, 2); bw.align();
      bw.grow(rawEnd - rawStart + 4);
      const len = rawEnd - rawStart;
      bw.buf[bw.bytePos++] = len & 255; bw.buf[bw.bytePos++] = (len >>> 8) & 255;
      bw.buf[bw.bytePos++] = ~len & 255; bw.buf[bw.bytePos++] = (~len >>> 8) & 255;
      bw.buf.set(data.subarray(rawStart, rawEnd), bw.bytePos); bw.bytePos += len;
      continue;
    }
    if (plan.dynBits <= plan.staticBits) {
      bw.write(last, 1); bw.write(2, 2);
      bw.write(plan.hlit - 257, 5); bw.write(plan.hdist - 1, 5); bw.write(plan.hclen - 4, 4);
      for (let i = 0; i < plan.hclen; i++) bw.write(plan.clLens[CL_ORDER[i]], 3);
      const clCodes = canonicalCodes(plan.clLens);
      for (const [s, ev, eb] of plan.rle) { bw.write(clCodes[s], plan.clLens[s]); if (eb > 0) bw.write(ev, eb); }
      const litCodes = canonicalCodes(plan.litLens);
      const distCodes = canonicalCodes(plan.distLens);
      for (let s = from; s < to; s++) {
        if (parse.kinds[s] === 0) bw.write(litCodes[parse.symA[s]], plan.litLens[parse.symA[s]]);
        else {
          const ls = LEN_SYM[parse.symA[s]], ds = DIST_SYM[parse.symB[s]];
          bw.write(litCodes[ls], plan.litLens[ls]);
          if (LEN_SYM_EXTRA[parse.symA[s]] > 0) bw.write(parse.symA[s] - LEN_BASE[ls - 257], LEN_SYM_EXTRA[parse.symA[s]]);
          bw.write(distCodes[ds], plan.distLens[ds]);
          if (DIST_SYM_EXTRA[parse.symB[s]] > 0) bw.write(parse.symB[s] - DIST_BASE[ds], DIST_SYM_EXTRA[parse.symB[s]]);
        }
      }
      bw.write(litCodes[256], plan.litLens[256]);
    } else {
      const litLens = new Uint8Array(288);
      for (let i = 0; i < 144; i++) litLens[i] = 8;
      for (let i = 144; i < 256; i++) litLens[i] = 9;
      for (let i = 256; i < 280; i++) litLens[i] = 7;
      for (let i = 280; i < 288; i++) litLens[i] = 8;
      const distLens = new Uint8Array(32).fill(5);
      const litCodes = canonicalCodes(litLens);
      const distCodes = canonicalCodes(distLens);
      bw.write(last, 1); bw.write(1, 2);
      for (let s = from; s < to; s++) {
        if (parse.kinds[s] === 0) bw.write(litCodes[parse.symA[s]], litLens[parse.symA[s]]);
        else {
          const ls = LEN_SYM[parse.symA[s]], ds = DIST_SYM[parse.symB[s]];
          bw.write(litCodes[ls], litLens[ls]);
          if (LEN_SYM_EXTRA[parse.symA[s]] > 0) bw.write(parse.symA[s] - LEN_BASE[ls - 257], LEN_SYM_EXTRA[parse.symA[s]]);
          bw.write(distCodes[ds], 5);
          if (DIST_SYM_EXTRA[parse.symB[s]] > 0) bw.write(parse.symB[s] - DIST_BASE[ds], DIST_SYM_EXTRA[parse.symB[s]]);
        }
      }
      bw.write(litCodes[256], 7);
    }
  }
  return bw.bytes();
}
function optimalZlib(data) {
  const n = data.length;
  const iterations = n > 2500000 ? 2 : 4;
  const matches = findMatches(data);
  let litCost = new Int32Array(288);
  for (let i = 0; i < 144; i++) litCost[i] = 8;
  for (let i = 144; i < 256; i++) litCost[i] = 9;
  for (let i = 256; i < 280; i++) litCost[i] = 7;
  for (let i = 280; i < 288; i++) litCost[i] = 8;
  let distCost = new Int32Array(32).fill(5);
  const costsFrom = (p, from, to) => {
    const litFreq = new Int32Array(288);
    const distFreq = new Int32Array(32);
    for (let s = from; s < to; s++) {
      if (p.kinds[s] === 0) litFreq[p.symA[s]]++;
      else { litFreq[LEN_SYM[p.symA[s]]]++; distFreq[DIST_SYM[p.symB[s]]]++; }
    }
    litFreq[256]++;
    const litLens = ensureUsable(litFreq, huffmanLengths(litFreq, 15));
    const distLens = ensureUsable(distFreq, huffmanLengths(distFreq, 15));
    return {
      lit: Int32Array.from(litLens, (l) => (l === 0 ? 20 : l)),
      dist: Int32Array.from(distLens, (l) => (l === 0 ? 20 : l)),
    };
  };
  const distArr = (dc) => {
    const arr = new Int32Array(32769);
    for (let d = 1; d <= 32768; d++) arr[d] = dc[DIST_SYM[d]] + DIST_SYM_EXTRA[d];
    return arr;
  };
  let parse = null;
  for (let it = 0; it < iterations; it++) {
    parse = parseRange(data, matches, litCost, distArr(distCost), 0, n);
    if (it + 1 === iterations) break;
    const c = costsFrom(parse, 0, parse.count);
    litCost = c.lit; distCost = c.dist;
  }
  let bestStream = null;
  for (let round = 0; round < 2; round++) {
    const bounds = splitSearch(parse);
    const stream = emitWithBounds(data, parse, bounds);
    if (bestStream === null || stream.length < bestStream.length) bestStream = stream;
    if (round === 1) break;
    const kinds = [], symA = [], symB = [], symPos = [];
    for (let b = 0; b + 1 < bounds.length; b++) {
      const from = bounds[b], to = bounds[b + 1];
      const rawStart = parse.symPos[from];
      const rawEnd = to < parse.count ? parse.symPos[to] : n;
      const c = costsFrom(parse, from, to);
      const sub = parseRange(data, matches, c.lit, distArr(c.dist), rawStart, rawEnd);
      for (let s = 0; s < sub.count; s++) { kinds.push(sub.kinds[s]); symA.push(sub.symA[s]); symB.push(sub.symB[s]); symPos.push(sub.symPos[s]); }
    }
    parse = { kinds, symA, symB, symPos, count: kinds.length };
  }
  const out = new Uint8Array(bestStream.length + 6);
  out[0] = 0x78; out[1] = 0xda;
  out.set(bestStream, 2);
  new DataView(out.buffer).setUint32(out.length - 4, adler32(data));
  return out;
}

// ---------- per-instance pipeline ----------
function zlibOf(raw, level) {
  const buf = deflateSync(raw, { level, memLevel: 9 });
  return new Uint8Array(buf.buffer, buf.byteOffset, buf.length);
}
function compressInstance(rgba, w, h) {
  const info = analyse(rgba);
  const forms = formsOf(rgba, info);
  let bestForm = forms.length === 1 ? forms[0] : null, bestScreen = Infinity;
  for (const form of forms.length === 1 ? [] : forms) {
    const strategies = form.ct === 3 ? [0, 1, 2, 4, 'minsum', 'entropy'] : [0, 1, 2, 3, 4, 'minsum', 'entropy'];
    for (const strategy of strategies) {
      const raw = makeRaw(form.samples, w, h, form.bpp, strategy);
      const bytes = zlibOf(raw, 6).length + form.overhead;
      if (bytes < bestScreen) { bestScreen = bytes; bestForm = form; }
    }
  }
  let raw = stripSelect(bestForm, w, h);
  if (bestForm.ct === 3) raw = flipRefine(raw, bestForm.samples, w, h, bestForm.bpp);
  const streams = [optimalZlib(raw), zlibOf(raw, 9)];
  let bestPng = null;
  for (const stream of streams) {
    const png = pngOfForm(w, h, bestForm, stream);
    if (bestPng === null || png.length < bestPng.length) bestPng = png;
  }
  return bestPng;
}
function safePng(rgba, w, h) {
  const form = { ct: 6, bpp: 4, samples: rgba, plte: null, trns: null, overhead: 0 };
  return pngOfForm(w, h, form, zlibOf(makeRaw(rgba, w, h, 4, 4), 9));
}
function squeeze(bytes) {
  const { w, h, rgba } = decodePng(bytes);
  let png = compressInstance(rgba, w, h);
  // Verify with our own decoder: exact pixels or fall back to a plain encoding.
  let ok = false;
  try {
    const back = decodePng(png);
    ok = back.w === w && back.h === h && back.rgba.length === rgba.length;
    if (ok) for (let i = 0; i < rgba.length; i++) if (back.rgba[i] !== rgba[i]) { ok = false; break; }
  } catch { ok = false; }
  if (!ok || png.length > MAX_ANSWER) png = safePng(rgba, w, h);
  return png;
}

for (const id of readdirSync(IN_DIR).sort()) {
  const inPath = join(IN_DIR, id, 'image.png');
  const outDir = join(OUT_DIR, id);
  mkdirSync(outDir, { recursive: true });
  const outPath = join(outDir, 'image.png');
  try {
    writeFileSync(outPath, squeeze(readFileSync(inPath)));
  } catch {
    copyFileSync(inPath, outPath);
  }
}
