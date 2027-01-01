const kana = /^[ァ-ヺー]+$/u;
const anchor = /^[ぁ-ゖァ-ヺー]$/u;
// Keep each glyph as one ruby base even when NFKC expands it (e.g. ㍿).
const compatibilitySymbol = /([㎜㎡℃℉№㈱㈲㈳㈶㈿㈻㈹㈾㊑㊒㊓㊖㍿㋿㍻㍼㍽㍾㎝㎞㎥㏄ℓ〼])/u;
const bearing = text => /[\p{Script=Han}\p{Script=Latin}\p{Script=Greek}㎏]/u.test(text) || compatibilitySymbol.test(text);

// Modernize historical kana in readings and visible anchors only. Keep the source spelling.
export const katakana = value => value.normalize("NFKC").replace(/[ぁ-ゖ]/gu,
  character => String.fromCodePoint(character.codePointAt(0) + 0x60)).replaceAll("ヰ", "イ").replaceAll("ヱ", "エ");
export const hiragana = value => value.replace(/[ァ-ヶ]/gu,
  character => String.fromCodePoint(character.codePointAt(0) - 0x60));
export const surfaceText = units => units.map(unit => unit.surface).join("");

function escapeToken(value) {
  return value.replace(/[ \/\\]/gu, "\\$&");
}

export function printUnits(units) {
  return units.map(unit => escapeToken(unit.surface) +
    (unit.reading ? "/" + escapeToken(unit.reading) : "")).join(" ");
}

export function parseUnits(input) {
  const units = [];
  let surface = "", reading = "", escaped = false, inReading = false;
  function flush() {
    if (!surface) {
      if (inReading) throw new Error("読みの前に表記を入力してください。");
      return;
    }
    const normalized = inReading ? katakana(reading) : null;
    if (inReading && !kana.test(normalized)) throw new Error("読みはひらがな・カタカナで入力してください。");
    units.push({surface, reading: normalized});
    surface = reading = "";
    inReading = false;
  }
  for (const char of input) {
    if (escaped) {
      if (!" /\\".includes(char)) throw new Error("バックスラッシュの直後に空白・スラッシュ・バックスラッシュを入力してください。");
      if (inReading) reading += char;
      else surface += char;
      escaped = false;
    } else if (char === "\\") escaped = true;
    else if (char === " ") flush();
    else if (char === "/" && !inReading) inReading = true;
    else if (inReading) reading += char;
    else surface += char;
  }
  if (escaped) throw new Error("末尾のバックスラッシュの後に文字が必要です。");
  flush();
  return units;
}

function anchorsMatch(visible, pronounced) {
  if (visible === "ヶ" || visible === "ケ") return "ヶケガカコ".includes(pronounced);
  visible = katakana(visible);
  if (visible === pronounced) return true;
  if (visible === "ッ") return pronounced === "ツ";
  return false;
}

const optionalReading = /^(?:[wｗ]+|(?:[〇○◯零一二三四五六七八九壱弐参壹貳參][\uFE00-\uFE0F\u{E0100}-\u{E01EF}]*){2,})$/u;

export const circleSymbols = surface => /^(?:[〇○◯][\uFE00-\uFE0F\u{E0100}-\u{E01EF}]*)+$/u.test(surface);
export const digitRun = surface => /^[0-9０-９]+$/u.test(surface);
export const allowsNoReading = surface => digitRun(surface) || (!circleSymbols(surface) && optionalReading.test(surface));

const mixedAt = surface => /[@＠]/u.test(surface) && /[\p{L}\p{Nd}]/u.test(surface);
export const requiresReading = surface => !circleSymbols(surface) && !allowsNoReading(surface) &&
  (bearing(surface) || mixedAt(surface) || /[0-9０-９]/u.test(surface) && /\p{L}/u.test(surface));

export function validReading(unit) {
  if (allowsNoReading(unit.surface)) return !unit.reading || kana.test(unit.reading);
  if (!unit.reading) return !requiresReading(unit.surface);
  const repetition = unit.surface.match(/^([ぁ-ゖァ-ヺｦ-ﾟー]+)×[2２]$/u);
  if (repetition && unit.reading === katakana(repetition[1]).repeat(2)) return true;
  const written = unit.surface.replace(/[〜～ーｰ]+/gu, "ー").split(compatibilitySymbol)
    .map((part, index) => index % 2 ? part : part.normalize("NFKC")).join("");
  // A Latin word can have a Japanese reading shorter than its spelling.
  const pieces = written.match(/\p{Script=Latin}[\p{Script=Latin}\p{M}]*(?:['’]\p{Script=Latin}[\p{Script=Latin}\p{M}]*)*|./gsu) ?? [];
  const memo = new Map();
  function match(i, j) {
    if (i === pieces.length) return j === unit.reading.length;
    const key = i + ":" + j;
    if (memo.has(key)) return memo.get(key);
    const next = pieces[i];
    let ok;
    if (anchor.test(next)) {
      ok = j < unit.reading.length && anchorsMatch(next, unit.reading[j]) && match(i + 1, j + 1);
    } else if (bearing(next) || (next === "@" && mixedAt(written))) {
      ok = false;
      for (let end = j + 1; !ok && end <= unit.reading.length; end++) ok = match(i + 1, end);
    } else if (requiresReading(unit.surface) && /[0-9]/u.test(next)) {
      ok = false;
      for (let end = j; !ok && end <= unit.reading.length; end++) ok = match(i + 1, end);
    } else {
      ok = match(i + 1, j);
    }
    memo.set(key, ok);
    return ok;
  }
  if (!bearing(written) && !mixedAt(written) && !pieces.some(piece => anchor.test(piece))) return false;
  return match(0, 0);
}

export function splitReading(whole, left, right, words) {
  if (!whole) return [];
  const found = [];
  for (let cut = 1; cut < whole.length; cut++) {
    const before = whole.slice(0, cut), after = whole.slice(cut);
    const score = Number((words[left] || []).includes(before)) + Number((words[right] || []).includes(after));
    if (score && validReading({surface: left, reading: before}) && validReading({surface: right, reading: after})) {
      found.push({before, after, score});
    }
  }
  const best = Math.max(...found.map(option => option.score));
  return found.filter(option => option.score === best);
}

// Source positions count code points within this detail item. A cut maps to a
// kana offset only for the same combined reading. Individual parts can still
// help when the reviewer changes just one side of a merged reading.
export function rememberRangeReadings(units, history = {parts: {}, cuts: {}}) {
  let start = 0, joined = "";
  const cuts = {};
  for (const {surface, reading} of units) {
    const end = start + [...surface].length;
    history.parts[start + ":" + end] = reading;
    joined += reading ?? "";
    cuts[end] = joined.length;
    start = end;
  }
  Object.assign(history.cuts[joined] ??= {}, cuts);
  return history;
}

export function repartitionDetail(surfaces, reference, original, history, words) {
  // Restore hidden numeric kana at their source positions before merging.
  let at = 0;
  const expanded = reference.map(unit => {
    const end = at + [...unit.surface].length;
    const key = at + ":" + end;
    at = end;
    const hidden = history?.numbers?.[key];
    return hidden && !unit.reading ? {...unit, reading: hidden} : unit;
  });
  const current = rememberRangeReadings(expanded);
  const initial = rememberRangeReadings(original);
  const joined = expanded.map(unit => unit.reading ?? "").join("");
  let start = 0;
  const hints = surfaces.map(surface => {
    const end = start + [...surface].length;
    const key = start + ":" + end;
    start = end;
    return {fixed: current.cuts[joined][end], unchanged: digitRun(surface) ? history?.parts[key] ?? null : current.parts[key],
      remembered: history?.cuts[joined]?.[end], edited: history?.parts[key],
      originalCut: initial.cuts[joined]?.[end], original: initial.parts[key]};
  });
  const readings = allocateRangeReadings(surfaces, expanded, words, hints, history);
  if (readings) return {ambiguous: false, units: surfaces.map((surface, i) => ({surface, reading: readings[i]}))};

  // Literal kana need no dictionary evidence, even if another part failed.
  const literal = surfaces.map(surface => /^[ぁ-ゖァ-ヺｦ-ﾟー]+$/u.test(surface) && kana.test(katakana(surface))
    ? katakana(surface) : null);
  const units = surfaces.map((surface, i) => ({surface, reading: hints[i].unchanged || literal[i]}));
  const missing = literal.flatMap((reading, i) => reading ? [] : [i]);
  // A single digit run between known kana can absorb any pronunciation (e.g. 21).
  // Offer that sound for this span without selecting it automatically.
  if (surfaces.length > 1 && missing.length === 1 && numericOptions(surfaces[missing[0]])) {
    const i = missing[0];
    const left = literal.slice(0, i).join(""), right = literal.slice(i + 1).join("");
    if (joined.length >= left.length + right.length && joined.startsWith(left) && joined.endsWith(right)) {
      const offset = [...surfaces.slice(0, i).join("")].length;
      if (history) (history.numbers ??= {})[offset + ":" + (offset + surfaces[i].length)] =
        joined.slice(left.length, joined.length - right.length);
      return {ambiguous: false, units};
    }
  }
  return {ambiguous: !!joined || missing.some(i => !numericOptions(surfaces[i])), units};
}

// Keep in sync with numeric_split_options in apply_yomi_review_issue.py.
// An isolated digit has no ruby by default, but can consume kana from a larger word.
const numberForms = ["ゼロ レイ", "イチ イッ ワン", "ニ ツー トゥー", "サン スリー", "ヨン ヨ シ フォー", "ゴ ファイブ",
  "ロク ロッ シックス", "ナナ シチ セブン", "ハチ ハッ エイト", "キュウ ク ナイン", "ジュウ ジュッ ジッ テン"];

function numericOptions(surface) {
  const digits = surface.normalize("NFKC");
  if (!digitRun(surface)) return null;
  const forms = /^(?:[0-9]|10)$/.test(digits) ? numberForms[Number(digits)] :
    digits === "100" ? "ヒャク ヒャッ" : digits === "1000" ? "セン" :
    /^[2-9]0$/.test(digits) ? numberForms[digits[0]].split(" ")[0] + "ジュウ" : "";
  const options = forms ? forms.split(" ") : [];
  if (/^[2-9]0$/.test(digits)) options.push(options[0].slice(0,-1) + "ッ", options[0].slice(0,-2) + "ッ");
  if (digits.length > 1) {
    const sequence = [...digits].map(d => numberForms[d].split(" ")[0]).join("");
    options.push(sequence);
    if (digits.includes("0")) options.push(sequence.replaceAll("ゼロ", "レイ"));
  }
  return ["", ...options];
}

function matchWeight(surface, reading, known, base) {
  if (!reading) return 0;
  if (known.includes(reading)) return base;
  const plain = "ガギグゲゴザジズゼゾダヂヅデドバビブベボパピプペポ".indexOf(reading[0]);
  if (plain >= 0 && known.includes("カキクケコサシスセソタチツテトハヒフヘホハヒフヘホ"[plain] + reading.slice(1))) return 1;
  if (reading.endsWith("ッ") && known.some(word => /[クキチツ]$/.test(word) &&
      word.slice(0,-1) === reading.slice(0,-1))) return 1;
  if (surface === "一" && reading === "イッ") return 1;
  return 0;
}

export function allocateRangeReadings(surfaces, reference, words, hints = null, history = null) {
  const joined = reference.map(unit => unit.reading || "").join("");
  const memo = new Map();
  const base = surfaces.length + 1;
  const numeric = surfaces.map(numericOptions);
  // If the other parts are known, the remaining kana belong to the single digit run.
  let prepared = numeric.filter(Boolean).length === 1 && surfaces.length > 1;
  function solve(i, offset) {
    if (i === surfaces.length) return offset === joined.length ? {score: 0, ways: 1, readings: []} : null;
    const key = i + ":" + offset;
    if (memo.has(key)) return memo.get(key);
    const surface = surfaces[i];
    const known = words[surface] ?? words[surface.normalize("NFKC")] ?? [];
    const hint = hints?.[i];
    const numbers = numeric[i];
    const literal = prepared && !numbers ? katakana(surface) : "";
    let best = null;
    const first = Math.max(offset, hint?.fixed ?? offset), last = hint?.fixed ?? joined.length;
    for (let end = first; end <= last; end++) {
      const reading = joined.slice(offset, end) || null;
      if (numbers) {
        if (!prepared && !numbers.includes(reading || "") && hint?.edited !== reading) continue;
      } else if (prepared && !known.includes(reading) && !(reading === literal && kana.test(literal))) {
        continue;
      } else if (!validReading({surface, reading}) ||
          (!reading && /[\p{Script=Katakana}\p{Script=Hiragana}ー]/u.test(surface))) continue;
      const suffix = solve(i + 1, end);
      if (!suffix) continue;
      // In detail review each stronger match beats all lower-ranked matches
      // combined. Only consider allocations that consume the current reading.
      const bonus = hint ?
        base ** 4 * Number(hint.remembered === end) + base ** 3 * Number(hint.edited === reading) +
        base ** 2 * Number(hint.originalCut === end) + base * Number(hint.original === reading) :
        2 * Number(reference.some(unit => unit.surface === surface && unit.reading === reading));
      const weight = numbers ? (numbers.includes(reading || "") ? (reading ? base : 0) : -1) : matchWeight(surface, reading, known, base);
      const score = suffix.score + weight + bonus * base ** 2;
      if (!best || score > best.score) best = {score, ways: suffix.ways, readings: [reading, ...suffix.readings]};
      else if (score === best.score) best.ways += suffix.ways;
    }
    memo.set(key, best);
    return best;
  }
  let result = solve(0, 0);
  if (prepared && result?.ways !== 1) {
    prepared = false;
    memo.clear();
    result = solve(0, 0);
  }
  if (result?.ways !== 1) return null;
  let start = 0;
  return result.readings.map((reading, i) => {
    const end = start + [...surfaces[i]].length;
    const key = start + ":" + end;
    start = end;
    if (!numeric[i]) return reading;
    if (history) (history.numbers ??= {})[key] = reading;
    // Preserve a reviewer-selected reading only at the same source span.
    return reading && history?.parts?.[key] === reading ? reading : null;
  });
}

export function indexedSearch(query) {
  if (!/[ /\\]/u.test(query)) {
    return {layer: "text", matches: text => text.includes(query)};
  }
  const wanted = parseUnits(query);
  return {
    layer: "tokens",
    matches: actual => wanted.length > 0 && actual.some((_, start) =>
      wanted.every((unit, i) => actual[start + i]?.[0] === unit.surface &&
        (!unit.reading || actual[start + i][1] === unit.reading))),
  };
}

export function searchMatcher(query) {
  const {layer, matches} = indexedSearch(query);
  return sentence => sentence.status !== "excluded" && matches(layer === "text" ? sentence.text :
    (sentence.units ?? []).map(unit => [unit.surface, unit.reading]));
}

export function alwaysHighlightReading(unit, units = []) {
  const {surface} = unit;
  if (unit.reading && unit.blind_confirmation === unit.reading) return false;
  // The ambiguous reading belongs to 何 even when the particle is a separate unit.
  return surface === "何か" || (surface === "何" && units.some(next =>
    next.start === unit.end && next.surface === "か")) ||
    /^表[さしすせそ][ぁ-ゖー]*$/u.test(surface) ||
    surface === "行って" || /^はい(?:[らりるれろ]|っ[たて])/.test(surface) ||
    (surface === "方" && unit.context_reading !== unit.reading);
}
