const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

function countLines(text) {
  const len = text.length;
  if (len === 0) return 0;
  let count = 0;
  let pos = 0;
  while (pos < len) {
    const nl = text.indexOf('\n', pos);
    if (nl === -1) {
      count++;
      break;
    }
    count++;
    pos = nl + 1;
  }
  return count;
}

function tokenizeOld(text, map, linesOut) {
  const len = text.length;
  if (len === 0) return new Int32Array(0);
  const est = (len >> 5) + 16;
  let ids = new Int32Array(est);
  let count = 0;
  let pos = 0;
  let nextId = 0;
  while (pos < len) {
    const nl = text.indexOf('\n', pos);
    const end = nl === -1 ? len : nl + 1;
    const line = text.slice(pos, end);
    linesOut.push(line);
    let id = map.get(line);
    if (id === undefined) {
      id = nextId++;
      map.set(line, id);
    }
    if (count === ids.length) {
      const next = new Int32Array(ids.length * 2);
      next.set(ids);
      ids = next;
    }
    ids[count++] = id;
    pos = end;
  }
  return ids.subarray(0, count);
}

function tokenizeNew(text, map, inNew, linesOut) {
  const len = text.length;
  if (len === 0) return new Int32Array(0);
  const est = (len >> 5) + 16;
  let ids = new Int32Array(est);
  let count = 0;
  let pos = 0;
  while (pos < len) {
    const nl = text.indexOf('\n', pos);
    const end = nl === -1 ? len : nl + 1;
    const line = text.slice(pos, end);
    linesOut.push(line);
    const id = map.get(line);
    if (id === undefined) {
      if (count === ids.length) {
        const next = new Int32Array(ids.length * 2);
        next.set(ids);
        ids = next;
      }
      ids[count++] = -1;
    } else {
      inNew[id] = 1;
      if (count === ids.length) {
        const next = new Int32Array(ids.length * 2);
        next.set(ids);
        ids = next;
      }
      ids[count++] = id;
    }
    pos = end;
  }
  return ids.subarray(0, count);
}

// Reusable V buffer and trace buffer
let vBuf = new Int32Array(4096);
function ensureVBuf(size) {
  if (vBuf.length < size) {
    vBuf = new Int32Array(Math.max(size, vBuf.length * 2));
  }
  return vBuf;
}

let traceBuf = new Int32Array(1 << 20); // 4 MB initial
function ensureTraceBuf(needed) {
  if (traceBuf.length < needed) {
    const next = new Int32Array(Math.max(needed, traceBuf.length * 2));
    next.set(traceBuf);
    traceBuf = next;
  }
  return traceBuf;
}

function myersMid(aIds, aStart, oldLen, bIds, bStart, newLen) {
  if (oldLen === 0 && newLen === 0) return [];
  if (oldLen === 0) return [{ kind: INSERT, count: newLen }];
  if (newLen === 0) return [{ kind: DELETE, count: oldLen }];

  const maxEdit = oldLen + newLen;
  const offset = maxEdit + 1;
  const vSize = 2 * maxEdit + 3;
  const v = ensureVBuf(vSize);
  v.fill(-2, 0, vSize);

  // d = 0
  let oldPos = -1;
  let newPos = -1;
  while (newPos + 1 < newLen && oldPos + 1 < oldLen && aIds[aStart + oldPos + 1] === bIds[bStart + newPos + 1]) {
    oldPos++;
    newPos++;
  }
  v[offset] = oldPos;
  if (oldPos + 1 >= oldLen && newPos + 1 >= newLen) {
    return oldPos >= 0 ? [{ kind: KEEP, count: oldPos + 1 }] : [];
  }

  // Store trace rows in flat preallocated traceBuf
  // Row d-1 (for d >= 1) has length 2*(d-1)+1 = 2*d - 1, starting at (d-1)*(d-1)
  let tBuf = traceBuf;
  let finalD = -1;
  let finalK = 0;
  let finalOldPos = -1;

  for (let d = 1; d <= maxEdit; d++) {
    const prevD = d - 1;
    const rowLen = 2 * prevD + 1;
    const rowStart = prevD * prevD;
    if (rowStart + rowLen > tBuf.length) {
      tBuf = ensureTraceBuf(rowStart + rowLen);
    }
    tBuf.set(v.subarray(offset - prevD, offset + prevD + 1), rowStart);

    for (let k = -d; k <= d; k += 2) {
      const remOld = v[offset + k - 1];
      const addOld = v[offset + k + 1];
      const canRemove = remOld !== -2 && remOld + 1 < oldLen;
      const canAdd = addOld !== -2 && addOld - k < newLen;
      if (!canRemove && !canAdd) {
        v[offset + k] = -2;
        continue;
      }
      const byDel = canRemove ? remOld + 1 : -2;
      const byIns = canAdd ? addOld : -2;
      let opOld = byDel >= byIns ? byDel : byIns;
      let opNew = opOld - k;
      while (opNew + 1 < newLen && opOld + 1 < oldLen && aIds[aStart + opOld + 1] === bIds[bStart + opNew + 1]) {
        opOld++;
        opNew++;
      }
      if (opOld + 1 >= oldLen && opNew + 1 >= newLen) {
        finalD = d;
        finalK = k;
        finalOldPos = opOld;
        break;
      }
      v[offset + k] = opOld;
    }
    if (finalD !== -1) break;
  }

  if (finalD === -1) {
    throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  // Backtrack from (finalD, finalK, finalOldPos)
  const runsRev = [];
  let k = finalK;
  let curOld = finalOldPos;

  for (let d = finalD; d >= 1; d--) {
    const prevD = d - 1;
    const rowLen = 2 * prevD + 1;
    const rowStart = prevD * prevD;
    const remOff = prevD + k - 1;
    const addOff = prevD + k + 1;
    const remOld = (remOff >= 0 && remOff < rowLen) ? tBuf[rowStart + remOff] : -2;
    const addOld = (addOff >= 0 && addOff < rowLen) ? tBuf[rowStart + addOff] : -2;
    const canRemove = remOld !== -2 && remOld + 1 < oldLen;
    const canAdd = addOld !== -2 && addOld - k < newLen;
    const byDel = canRemove ? remOld + 1 : -2;
    const byIns = canAdd ? addOld : -2;

    let kind, startOld, prevK, prevOld;
    if (byDel >= byIns) {
      kind = DELETE;
      startOld = byDel;
      prevK = k - 1;
      prevOld = remOld;
    } else {
      kind = INSERT;
      startOld = byIns;
      prevK = k + 1;
      prevOld = addOld;
    }

    const common = curOld - startOld;
    if (common > 0) {
      pushRunRev(runsRev, KEEP, common);
    }
    pushRunRev(runsRev, kind, 1);
    k = prevK;
    curOld = prevOld;
  }

  // d = 0 common prefix
  if (curOld + 1 > 0) {
    pushRunRev(runsRev, KEEP, curOld + 1);
  }

  runsRev.reverse();
  return runsRev;
}

function pushRunRev(runsRev, kind, count) {
  const last = runsRev.length > 0 ? runsRev[runsRev.length - 1] : undefined;
  if (last !== undefined && last.kind === kind) {
    last.count += count;
  } else {
    runsRev.push({ kind, count });
  }
}

function written(op, line) {
  return line.charCodeAt(line.length - 1) === 10 ? `${op}${line}` : `${op}${line}\n%\n`;
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldText = input.old;
  const newText = input.new;

  if (oldText === newText) {
    const n = countLines(oldText);
    return `${FORMAT} old=${n} new=${n} hunks=0 deleted=0 inserted=0\n`;
  }

  const map = new Map();
  const a = [];
  const b = [];
  const aIds = tokenizeOld(oldText, map, a);
  const inNew = new Uint8Array(map.size);
  const bIds = tokenizeNew(newText, map, inNew, b);

  const n = aIds.length;
  const m = bIds.length;

  let prefix = 0;
  const minNM = n < m ? n : m;
  while (prefix < minNM && aIds[prefix] === bIds[prefix]) prefix++;

  let suffix = 0;
  const maxSuf = (n - prefix < m - prefix ? n - prefix : m - prefix);
  while (suffix < maxSuf && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;

  const aEnd = n - suffix;
  const bEnd = m - suffix;

  // Filter middle to only lines present in both
  const aMid = new Int32Array(aEnd - prefix);
  const aOrig = new Int32Array(aEnd - prefix);
  let aMidLen = 0;
  for (let i = prefix; i < aEnd; i++) {
    const id = aIds[i];
    if (inNew[id] === 1) {
      aMid[aMidLen] = id;
      aOrig[aMidLen] = i;
      aMidLen++;
    }
  }

  const bMid = new Int32Array(bEnd - prefix);
  const bOrig = new Int32Array(bEnd - prefix);
  let bMidLen = 0;
  for (let j = prefix; j < bEnd; j++) {
    const id = bIds[j];
    if (id !== -1) {
      bMid[bMidLen] = id;
      bOrig[bMidLen] = j;
      bMidLen++;
    }
  }

  const midRuns = myersMid(aMid, 0, aMidLen, bMid, 0, bMidLen);

  // Map KEEP runs back to original coordinates to build changes
  const changes = [];
  let lastA = prefix - 1;
  let lastB = prefix - 1;
  let ai = 0;
  let bi = 0;
  let deleted = 0;
  let inserted = 0;

  for (let i = 0; i < midRuns.length; i++) {
    const r = midRuns[i];
    if (r.kind === KEEP) {
      for (let k = 0; k < r.count; k++) {
        const oa = aOrig[ai++];
        const ob = bOrig[bi++];
        const dels = oa - lastA - 1;
        const ins = ob - lastB - 1;
        if (dels > 0 || ins > 0) {
          changes.push({ o: lastA + 1, p: lastB + 1, dels, ins });
          deleted += dels;
          inserted += ins;
        }
        lastA = oa;
        lastB = ob;
      }
    } else if (r.kind === DELETE) {
      ai += r.count;
    } else {
      bi += r.count;
    }
  }
  const tailDels = aEnd - lastA - 1;
  const tailIns = bEnd - lastB - 1;
  if (tailDels > 0 || tailIns > 0) {
    changes.push({ o: lastA + 1, p: lastB + 1, dels: tailDels, ins: tailIns });
    deleted += tailDels;
    inserted += tailIns;
  }

  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) {
      h.push(c);
    } else {
      hunks.push([c]);
    }
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi];
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = first.o > CONTEXT ? first.o - CONTEXT : 0;
    const newStart = first.p - (first.o - oldStart);
    const remAfter = n - (last.o + last.dels);
    const after = remAfter < CONTEXT ? remAfter : CONTEXT;
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
