import {circleSymbols, digitRun, allocateRangeReadings, rememberRangeReadings, requiresReading} from "./syntax.js?v=numeric-ruby";

const storageKey = "ja-yomi-review-sessions-v1:" + new URL("./", import.meta.url).pathname;

export async function openSessionStore(onChange) {
  const writable = navigator.locks ? await new Promise((resolve, reject) => {
    navigator.locks.request(storageKey, {ifAvailable: true}, lock => {
      resolve(Boolean(lock));
      if (lock) return new Promise(() => {});
    }).catch(reject);
  }) : true;
  let saved = localStorage.getItem(storageKey);
  window.addEventListener("storage", event => {
    if (event.key !== storageKey && event.key !== null) return;
    saved = localStorage.getItem(storageKey);
    onChange(JSON.parse(saved || "[]"));
  });
  return {
    writable,
    sessions: JSON.parse(saved || "[]"),
    write(sessions) {
      if (!writable || localStorage.getItem(storageKey) !== saved) {
        throw new Error("別のタブで作業が更新されました。ページを再読み込みしてください。");
      }
      const next = JSON.stringify(sessions);
      localStorage.setItem(storageKey, next);
      saved = next;
    },
  };
}

export function reconcileSubmissions(sessions, receipts = {}) {
  const next = [];
  for (const session of sessions) {
    const receipt = session.phase === "submitted" ? receipts[session.payload.submission] : undefined;
    if (["applied", "returned"].includes(receipt?.status)) continue;
    next.push(receipt?.status === "rejected" ? {...session, phase: "rejected", receipt} : session);
  }
  return next.length !== sessions.length || next.some((item, i) => item !== sessions[i]) ? next : sessions;
}

export function returnedScope(session) {
  return [...session.docs.map(doc => doc.number), ...(session.payload?.drop_returned ?? [])];
}

export function pendingReturn(session, index) {
  const parent = session.returnOf ?? session.payload?.return_of;
  if (!parent) return true;
  const pending = index.submission_receipts?.[parent]?.returned ?? [];
  return returnedScope(session).every(number => pending.some(item => item.doc === number && !item.child));
}

export function returnedReviewState(submission, receipt, sessions) {
  const unresolved = (receipt.returned ?? []).filter(item => !item.child);
  const outstanding = new Set(unresolved.map(item => item.doc));
  const waiting = sessions.filter(session => session.phase === "submitted" && session.payload?.return_of === submission)
    .map(session => ({session, documents: returnedScope(session).filter(number => outstanding.has(number))}))
    .filter(item => item.documents.length);
  const submitted = new Set(waiting.flatMap(item => item.documents));
  return {reviewable: unresolved.filter(item => !submitted.has(item.doc)), waiting};
}

export const dictionaryEntryVersion = entry => entry.id + ":" + entry.revision;
export const dictionaryDeclineVersion = item => JSON.stringify([item.submission, item.surface, item.reading]);
export const dictionaryPendingVersion = item => "pending:" + item.submission;

export function dictionaryHistoryVersions(index) {
  const record = (version, event) => ({version, date: Date.parse(event?.date) || 0, issue: event?.issue ?? 0});
  return [
    ...(index.dictionary_history ?? []).map(entry => record(dictionaryEntryVersion(entry), entry.events.at(-1))),
    ...(index.dictionary_declines ?? []).map(item => record(dictionaryDeclineVersion(item), item)),
    ...(index.dictionary_pending ?? []).map(item => record(dictionaryPendingVersion(item), item)),
  ].sort((a, b) => a.date - b.date || a.issue - b.issue).map(item => item.version);
}

export function submissionReservation(sessions, index, number, activeId) {
  return sessions.find(session => session.id !== activeId && session.phase !== "rejected" &&
    (session.payload?.drop_returned?.includes(number) || session.docs.some(doc => doc.number === number &&
      (session.phase !== "prepared" || index.documents.some(current =>
        current.number === number && current.revision === doc.revision)))));
}

export function staleDocuments(session, index) {
  const revisions = new Map(index.documents.map(doc => [doc.number, doc.revision]));
  return session.docs.filter(doc => revisions.get(doc.number) !== doc.revision).map(doc => doc.number);
}

const skipped = row => row.status.startsWith("skip_");
const sentenceIn = (doc, number) => doc?.sentences.find(row => row.number === number && row.status !== "excluded");
const spanUnit = (units, [start, end]) => units.find(unit => unit.start === start && unit.end === end);
const sameSpan = (first, second) => first?.[0] === second?.[0] && first?.[1] === second?.[1];
export const isReviewRangeEdit = action => ["clear", "mark_kana", "mark_number", "mark_symbol", "mark_group"].includes(action);

export function missingRequiredRuby(unit) {
  if (unit.reading || circleSymbols(unit.surface) ||
      /^[0-9０-９]+(?:[,，][0-9０-９]{3})*(?:[.．][0-9０-９]+)?$/u.test(unit.surface)) return false;
  if (unit.review?.includes("missing_required_ruby")) return true;
  if (unit.target === undefined) return requiresReading(unit.surface);
  return unit.target && (!unit.choices?.some(choice => choice.reading === null) || Boolean(unit.review?.length));
}

export function firstMissingRuby(doc, operations) {
  const relevant = operations.filter(op => op.doc === doc.number);
  const documentAction = relevant.find(op => op.sentence === undefined && ["skip", "unskip", "exclude"].includes(op.op))?.op;
  if (["skip", "exclude"].includes(documentAction) || (doc.skipped && documentAction !== "unskip")) return;
  for (const original of doc.sentences) {
    const actions = relevant.filter(op => op.sentence === original.number);
    const scope = actions.find(op => ["skip", "unskip", "exclude"].includes(op.op))?.op;
    if (original.status === "excluded" || ["skip", "exclude"].includes(scope) ||
        (skipped(original) && scope !== "unskip")) continue;
    const row = scope === "unskip" ? {...original, ...original.restorable} : original;
    const base = row.units?.length ? row.units : (row.tentative_boundary?.units ??
      (row.text ? [[0, [...row.text].length, row.text]] : [])).map(([start, end, surface]) => ({start, end, surface}));
    const missing = new Map(base.filter(missingRequiredRuby).map(unit => [unit.start, unit]));
    for (const op of actions) {
      if (op.op === "resolve_boundary" && !row.units?.length) missing.clear();
      if (op.op === "review_comment") {
        for (const {span} of row.detail ?? []) for (const [start, unit] of missing) {
          if (start >= span[0] && unit.end <= span[1]) missing.delete(start);
        }
      }
      if (op.op === "reading" || op.op === "clear") {
        const unit = base.find(unit => unit.start === op.span[0] && unit.end === op.span[1]);
        if (op.op === "clear" || op.reading || unit?.choices?.some(choice => choice.reading === null)) missing.delete(op.span[0]);
        else if (unit?.target) missing.set(unit.start, unit);
      }
      if (op.op === "split_reading") {
        const unit = spanUnit(base, op.span);
        const option = unit?.split_suggestions?.[op.choice];
        if (option?.kind === "missing_kana_number" && missingRequiredRuby(unit) &&
            option.units.every(part => !missingRequiredRuby(part))) missing.delete(unit.start);
      }
      if (op.op === "replace_units" || op.op === "replace_range") {
        let start = op.span?.[0] ?? 0;
        const end = op.span?.[1] ?? Infinity;
        for (const key of missing.keys()) if (start <= key && key < end) missing.delete(key);
        for (const part of op.units) {
          const next = start + [...part.surface].length;
          // Preserve contextual targets (e.g. ㊍ in dates) across reading edits.
          const existing = base.find(unit => unit.start === start && unit.end === next && unit.surface === part.surface);
          if (missingRequiredRuby({...existing, ...part})) missing.set(start, part);
          start = next;
        }
      }
    }
    if (missing.size) return {sentence: row.number, surface: missing.values().next().value.surface};
  }
}

export function reviewMarkOperation(unit) {
  if (!unit || unit.target) return null;
  if (!unit.reading && /^[0-9０-９]+(?:[,，][0-9０-９]{3})*(?:[.．][0-9０-９]+)?$/u.test(unit.surface)) return "mark_number";
  if (unit.reading && /^[\p{Script=Hiragana}\p{Script=Katakana}ーｰ〜～・･]+$/u.test(unit.surface)) return "mark_kana";
  if (!unit.reading && unit.surface !== "〇" && circleSymbols(unit.surface)) return "mark_symbol";
  if (!unit.reading && /^[\p{P}\p{S}\p{M}]+$/u.test(unit.surface) && /[\p{P}\p{S}]/u.test(unit.surface)) return "mark_symbol";
  return null;
}

// Prefer actual searches over overlapping no-search notes. Keep ranges disjoint
// because the renderer advances through the source characters only once.
export function nameDisplay(sentence, searches = []) {
  const ranges = [...searches];
  const components = [];
  for (const {span: [a, b], parts, kind} of sentence.known_names ?? []) {
    if (kind === "standard_surname" || ranges.some(([x, y]) => x < b && a < y)) continue;
    ranges.push([a, b, kind === "wikipedia" ? kind : "known"]);
    components.push(...parts);
  }
  // Search receipts store the full span only. Keep existing unit boundaries.
  for (const {start, end} of sentence.units ?? []) {
    if (searches.some(([a, b]) => a <= start && end <= b)) components.push([start, end]);
  }
  return {nameRanges: ranges.sort(([a], [b]) => a - b), nameComponents: components};
}

export function insideNamePart(sentence, cut) {
  return sentence.nameComponents?.some(([a, b]) => a < cut && cut < b);
}

export function readingSplits(unit, state) {
  return (unit.split_suggestions ?? []).flatMap(({units: parts, kind, required}, choice) =>
    (!["kana_boundary", "dictionary_candidate", "document_candidate", "provisional_b"].includes(kind) || state === "bulk") &&
    (kind === "missing_kana_number" ? missingRequiredRuby(unit) :
      parts.map(part => part.reading).join("") === unit.reading) ? [{parts, choice, required, kind}] : []);
}

export function splitOffsets(parts) {
  let offset = 0;
  return parts.slice(0, -1).map(part => offset += [...part.surface].length);
}

export function readingSplitEdit(option, cut, activeCuts, mark, state) {
  const offsets = splitOffsets(option.parts);
  const cuts = state === "bulk" && offsets.length > 1
    ? offsets.filter(offset => offset === cut ? !activeCuts.includes(offset) : activeCuts.includes(offset))
    : mark === "=" ? offsets : [];
  const op = cuts.length ? "split_reading" : option.required ? "keep_kana_boundary" : null;
  return op ? {op, choice: option.choice, ...(cuts.length && cuts.length < offsets.length ? {cuts} : {})} : null;
}

export function isDictionaryCandidateUnit(row, unit) {
  return Boolean(unit?.reading && !unit.provisional_b && row.dictionary?.some(badge =>
    ["candidate", "proposed"].includes(badge.kind) && badge.span[0] === unit.start && badge.span[1] === unit.end &&
    badge.surface === unit.surface && badge.reading === unit.reading));
}

export function candidateSplitState(doc, row, entry, edits) {
  const split = edits.get(doc.number + ":" + row.number + ":" + entry.span[0] + ":split");
  const prefix = doc.number + ":" + row.number + ":" + entry.span[0];
  const grouped = edits.get(prefix + ":provisional-b") ?? edits.get(prefix + ":repeated");
  const edit = split?.span?.[1] === entry.span[1] ? split : grouped?.span?.[1] === entry.span[1] ? grouped : null;
  if (!edit) return null;
  if (edit.op === "mark_group" || edit.marks?.length || edit.provisional_b && edit.individual) return "withdraw";
  if (!["split_reading", "split_dictionary_candidate"].includes(edit.op) && !(edit.units?.length > 1)) return null;
  if (entry.kind !== "candidate" || entry.reading_addition || edit.provisional_b ||
      (edit.op === "split_dictionary_candidate" && (!edit.units || edit.allocated || edit.reading !== entry.reading))) return "withdraw";
  return "internal";
}

export function selectCandidateReading(split, i, reading) {
  const {allocated = split.units, ...action} = split;
  action.units = split.units.map((part, index) => index === i ? {...part, reading} : part);
  // Showing the original sound of the digits preserves the full candidate reading.
  const baseline = digitRun(action.units[i].surface)
    ? allocated.map((part, index) => index === i ? action.units[i] : part) : allocated;
  if (action.units.some((part, index) => part.reading !== baseline[index].reading)) action.allocated = baseline;
  return action;
}

export function allocateCandidateSplit(unit, cuts, reading, words, history) {
  const chars = [...unit.surface];
  const edges = [0, ...cuts, chars.length];
  const surfaces = cuts.concat(chars.length).map((end, i) => chars.slice(edges[i], end).join(""));
  const reference = unit.split_suggestions?.find(option =>
    option.units.map(part => part.reading ?? "").join("") === reading &&
    option.units.map(part => part.surface).join("") === unit.surface)?.units ?? [{surface: unit.surface, reading}];
  const readings = allocateRangeReadings(surfaces, reference, words, null, history);
  return readings && surfaces.map((surface, i) => ({surface, reading: readings[i]}));
}

function availableRow(row) {
  return row?.restorable ? {...row, ...row.restorable} : row;
}

function unitsIn(row, span) {
  const units = row?.units ?? [];
  return span ? units.filter(unit => span[0] <= unit.start && unit.end <= span[1]) : units;
}

export function editReplayBase(doc, edit) {
  if (doc && edit.op === "exclude" && edit.sentence === undefined) {
    return JSON.stringify(doc.sentences.map(row => [row.number, row.text]));
  }
  const row = availableRow(sentenceIn(doc, edit.sentence));
  if (!row) return undefined;
  const units = row.units ?? [];
  if (edit.provisional_b || edit.layout?.provisional !== undefined) {
    const start = edit.layout?.provisional ?? edit.span[0];
    const group = provisionalGroups(doc, new Map()).find(group => group.members.length > 1 &&
      group.members.some(member => member.sentence === edit.sentence && member.span[0] === start));
    if (!group || (edit.provisional_b && (JSON.stringify(group.provisional) !== JSON.stringify(edit.provisional_b) ||
        edit.span[1] !== start + [...group.surface].length))) return undefined;
    return JSON.stringify([group.provisional, group.suggestedLayouts.map(({parts}) => parts.map(p => [p.surface, p.reading])),
      group.members.map(member => [member.sentence, member.span, member.units[0].choices?.map(choice => choice.reading)])]);
  }
  if (edit.layout) {
    const [start, end] = edit.span;
    const joins = row.tentative_boundary?.joins?.filter(join =>
      start <= join.cut && join.cut <= end && join.rule === edit.layout.rule);
    const related = units.filter(unit => (unit.start < end && start < unit.end) ||
      joins?.some(join => unit.start === join.cut || unit.end === join.cut));
    const signatures = related.map(unit => [unit.start, unit.end, unit.surface, unit.reading,
      unit.choices?.map(choice => choice.reading), unit.split_suggestions]);
    return JSON.stringify([signatures, joins, row.dictionary_joins?.filter(join => start <= join.cut && join.cut <= end)]);
  }
  if (["replace_units", "revert", "review_comment"].includes(edit.op)) {
    return JSON.stringify([row.text, units.map(unit => [unit.start, unit.end, unit.reading]), row.direct_edits,
      row.detail?.map(note => [note.span, note.units])]);
  }
  if (edit.op === "replace_range" || edit.op === "mark_group") {
    const units = unitsIn(row, edit.span).map(unit => [unit.start, unit.end, unit.surface, unit.reading]);
    if (edit.learned_boundary) return JSON.stringify([units, row.learned_boundaries?.find(choice => sameSpan(choice.span, edit.span))]);
    return JSON.stringify(edit.group ? [units, doc.repeated_expressions?.find(group => group.surface === edit.group)] : units);
  }
  if (["split_reading", "keep_kana_boundary"].includes(edit.op)) {
    const unit = spanUnit(units, edit.span);
    return JSON.stringify([unit?.surface, unit?.reading, unit?.split_suggestions?.[edit.choice]]);
  }
  if (edit.op === "split_dictionary_candidate") {
    const unit = spanUnit(units, edit.span);
    const available = unit?.reading === edit.reading || unit?.choices?.some(choice => choice.reading === edit.reading);
    return JSON.stringify([unit?.surface, unit?.reading, Boolean(available), isDictionaryCandidateUnit(row, unit)]);
  }
  if (edit.op === "join_dictionary_boundaries") {
    return JSON.stringify(row.dictionary_joins?.filter(choice => edit.cuts.includes(choice.cut)) ?? []);
  }
  const span = edit.span;
  return span ? [...row.text].slice(...span).join("") : row.text;
}

export function editorReplayEdit(key, doc) {
  const [, id, start, kind] = key.split(":");
  const sentence = Number(id);
  if (kind !== "review-range") return {op: "replace_units", sentence};
  const span = sentenceIn(doc, sentence)?.detail?.find(note => note.span[0] === Number(start))?.span;
  return span && {op: "replace_range", sentence, span};
}

function replayableEdit(edit, doc, previous) {
  const row = edit.sentence === undefined ? null : sentenceIn(doc, edit.sentence);
  if (edit.sentence !== undefined && !row) return false;
  const base = edit.replayBase ?? editReplayBase(previous, edit);
  const currentBase = editReplayBase(doc, edit);
  if (base !== undefined && base !== currentBase) return false;
  if (edit.op === "skip" || edit.op === "unskip") {
    return (row ? skipped(row) : Boolean(doc.skipped)) === (edit.op === "unskip");
  }
  if (edit.op === "exclude") return base !== undefined;
  const available = availableRow(row), units = available?.units ?? [];
  if (edit.layout) return base !== undefined;
  if (edit.op === "reading" || (isReviewRangeEdit(edit.op) && edit.op !== "mark_group")) {
    const unit = spanUnit(units, edit.span);
    const mark = edit.op !== "clear" && edit.op !== "reading";
    if ((mark ? reviewMarkOperation(unit) !== edit.op : !unit?.target) || unit.reading !== edit.prior) return false;
    if (edit.op === "reading") return unit.choices.some(choice => choice.reading === edit.reading);
    return true;
  }
  if (base === undefined) return false;
  switch (edit.op) {
    case "replace_units": return edit.units.map(unit => unit.surface).join("") === row.text;
    case "revert": return Boolean(row.direct_edits);
    case "review_comment": return doc.state === "detail" && Boolean(row.detail?.length);
    case "mark_group":
    case "replace_range": return edit.provisional_b ? doc.state === "bulk" && currentBase !== undefined :
      edit.learned_boundary ? doc.state === "bulk" &&
      row.learned_boundaries?.some(choice => sameSpan(choice.span, edit.span)) :
      edit.group ? doc.state === "bulk" && doc.repeated_expressions?.some(group =>
      group.surface === edit.group && group.occurrences.some(([sentence, ...span]) =>
        sentence === edit.sentence && sameSpan(span, edit.span))) :
      doc.state === "detail" && row.detail?.some(note => sameSpan(note.span, edit.span));
    case "join_dictionary_boundaries":
      return doc.state === "bulk" && edit.cuts.every(cut => row.dictionary_joins?.some(join => join.cut === cut));
    case "split_dictionary_candidate":
      return doc.state === "bulk" && isDictionaryCandidateUnit(available, spanUnit(units, edit.span));
    case "split_reading":
    case "keep_kana_boundary": {
      const option = spanUnit(units, edit.span)?.split_suggestions?.[edit.choice];
      return Boolean(option && (edit.op === "split_reading" || option.required));
    }
    default: return false;
  }
}

export function replaySession(session, index, docs, previousDocs = new Map()) {
  const stale = new Set(staleDocuments(session, index));
  if (!stale.size) return session;
  const expected = session.mode === "completed" ? "completed" : session.queue;
  const compatible = new Map(docs.filter(doc => doc.state === expected).map(doc => [doc.number, doc]));
  const previous = number => previousDocs.get(number);
  const originalEdits = new Map(session.edits ?? []);
  const kept = new Map([...originalEdits].filter(([, edit]) => compatible.has(edit.doc) &&
    (!stale.has(edit.doc) || replayableEdit(edit, compatible.get(edit.doc), previous(edit.doc)))));
  for (const [key, edit] of kept) {
    if (!stale.has(edit.doc) || !isAnnotationEdit(edit)) continue;
    const row = sentenceIn(compatible.get(edit.doc), edit.sentence);
    if (skipped(row) && kept.get(edit.doc + ":" + edit.sentence + ":scope")?.op !== "unskip") kept.delete(key);
  }
  // A selected layout and the reading edits made against it replay as a group.
  const groups = [];
  for (const [key, edit] of originalEdits) {
    if (!stale.has(edit.doc) || !edit.layout) continue;
    const scope = edit.doc + ":" + edit.sentence + ":";
    const {dictionary, split, choice, provisional} = edit.layout;
    const selected = cut => originalEdits.has(scope + cut + ":dictionary-join");
    if (provisional !== undefined && originalEdits.has(scope + provisional + ":provisional-b")) {
      groups.push([key, scope + provisional + ":provisional-b"]);
    } else if (dictionary?.every(selected) && !edit.span.some(selected)) {
      groups.push([key, ...dictionary.map(cut => scope + cut + ":dictionary-join")]);
    } else if (split !== undefined && originalEdits.get(scope + split + ":split")?.choice === choice) {
      groups.push([key, scope + split + ":split"]);
    }
  }
  let removed;
  do {
    removed = false;
    for (const group of groups) if (group.some(key => !kept.has(key))) {
      for (const key of group) if (kept.delete(key)) removed = true;
    }
  } while (removed);
  const edits = [...kept].map(([key, edit]) => [key, edit.replayBase === undefined
    ? {...edit, replayBase: editReplayBase(compatible.get(edit.doc), edit)} : edit]);
  const editors = (session.editors ?? []).filter(([key, draft]) => {
    const number = Number(key.split(":")[0]);
    const doc = compatible.get(number);
    if (!doc || !stale.has(number)) return Boolean(doc);
    const edit = editorReplayEdit(key, doc);
    const old = previous(number);
    const oldEdit = old && editorReplayEdit(key, old);
    const base = draft.replayBase ?? (oldEdit && editReplayBase(old, oldEdit));
    return edit && base !== undefined && base === editReplayBase(doc, edit);
  });
  const nextDocs = session.docs.filter(({number}) => compatible.has(number))
    .map(({number}) => ({number, revision: compatible.get(number).revision}));
  const voting = votingDocuments([...compatible.values()], kept);
  const votes = dictionaryVotes(voting);
  const fresh = freezeDictionaryVotes(votes, nextDocs);
  const dictionaryDecisions = Object.fromEntries(Object.entries(fresh).map(([key, vote]) => {
    const prior = session.dictionaryDecisions?.[key];
    return [key, prior && (sameProposal(prior.proposal, vote.proposal) || !prior.proposal && !vote.proposal)
      ? {...vote, enabled: prior.enabled} : {...vote, enabled: false}];
  }));
  const dictionaryOverrides = Object.fromEntries(Object.entries(session.dictionaryOverrides ?? {}).filter(([key]) => {
    const prior = session.dictionaryDecisions?.[key]?.proposal;
    const current = dictionaryDecisions[key]?.proposal;
    return votes.has(key) && (sameProposal(prior, current) || !prior && !current);
  }));
  const proposed = new Set(voting.flatMap(doc => doc.sentences.flatMap(row =>
    (row.dictionary ?? []).filter(entry => entry.kind === "proposed")
      .map(entry => JSON.stringify([entry.lemma, entry.reading])))));
  const dictionaryDisabled = (session.dictionaryDisabled ?? []).filter(key => proposed.has(key));
  const offeredJoins = new Set([...compatible.values()].flatMap(doc => doc.sentences.flatMap(row =>
    (availableRow(row).tentative_boundary?.joins ?? []).map(join => join.rule))));
  const boundaryJoins = (session.boundaryJoins ?? []).filter(rule => offeredJoins.has(rule));
  const failed = (session.edits?.length ?? 0) - edits.length + (session.editors?.length ?? 0) - editors.length +
    (session.dictionaryDisabled?.length ?? 0) - dictionaryDisabled.length +
    Object.keys(session.dictionaryOverrides ?? {}).length - Object.keys(dictionaryOverrides).length +
    (session.boundaryJoins?.length ?? 0) - boundaryJoins.length;
  const acceptPos = Object.fromEntries([...compatible].map(([number, doc]) => [number,
    (session.acceptPos?.[number] ?? []).filter(id => doc.sentences.some(row => row.detail?.some(item => item.approval_id === id)))]));
  return {...session, acceptPos, docs: nextDocs, edits, editors, boundaryJoins, dictionaryDecisions, dictionaryDisabled, dictionaryOverrides,
    replayWarning: {documents: [...new Set([...(session.replayWarning?.documents ?? []), ...stale])],
      failed: (session.replayWarning?.failed ?? 0) + failed}};
}


// Use attested layouts as defaults and retain the sentence’s explicit split suggestions.
export function repeatedGroup(doc, group, edits) {
  const members = (digitRun(group.surface) ? [] : group.occurrences).flatMap(([sentence, start, end]) => {
    const row = sentenceIn(doc, sentence);
    const units = row?.units?.filter(u => u.start < end && start < u.end);
    const eligible = row?.status === "draft" || (row?.status === "boundary_review" && row.tentative_boundary);
    if (!eligible || row.tentative_boundary?.joins?.length || row.dictionary_joins?.length || units?.[0]?.start !== start ||
        units.at(-1).end !== end || units.some(u => missingRequiredRuby(u) ||
          u.provisional_b || u.split_suggestions?.some(item => item.required || item.kind === "provisional_b"))) return [];
    if (["skip", "exclude"].includes(edits.get(doc.number + ":" + sentence + ":scope")?.op)) return [];
    const prefix = doc.number + ":" + sentence + ":" + start;
    const key = prefix + ":repeated";
    const candidateSplit = edits.get(prefix + ":split")?.op === "split_dictionary_candidate";
    return [{sentence, span: [start, end], key, units, edit: edits.get(key), candidateSplit}];
  });
  const signatures = new Map();
  for (const {units} of members) {
    const signature = JSON.stringify(units.map(({surface, reading}) => ({surface, reading})));
    if (!signatures.has(signature)) signatures.set(signature, units);
  }
  const layouts = [...signatures.values()].sort((a, b) => a.length - b.length);
  const nested = layouts.every((units, i) => !i ||
    layouts[i - 1].slice(0, -1).every(part => units.some(unit => unit.end - units[0].start ===
      part.end - layouts[i - 1][0].start)));
  // Include kana-only component readings in the comparison.
  const consistent = new Set(layouts.map(units => units.map(u => u.reading ?? "").join(""))).size === 1;
  const suggestedLayouts = [];
  for (const {units, sentence, span} of members) {
    for (const choice of sentenceIn(doc, sentence).learned_boundaries ?? []) {
      if (!choice.loop || choice.span[0] < span[0] || choice.span[1] > span[1]) continue;
      const before = units.filter(u => u.end <= choice.span[0]);
      const after = units.filter(u => u.start >= choice.span[1]);
      for (const layout of choice.alternatives) {
        suggestedLayouts.push({parts: [...before, ...layout, ...after], existingCuts: [], loop: true});
      }
    }
    for (const [i, unit] of units.entries()) {
      for (const option of unit.split_suggestions ?? []) {
        if (option.required || option.kind === "missing_kana_number" ||
            option.units.map(part => part.surface).join("") !== unit.surface ||
            option.units.map(part => part.reading).join("") !== unit.reading) continue;
        const parts = [...units.slice(0, i), ...option.units, ...units.slice(i + 1)];
        const existingCuts = units.slice(0, -1).map(part => part.end - units[0].start);
        suggestedLayouts.push({parts, existingCuts});
      }
    }
  }
  return {surface: group.surface, members, layouts, suggestedLayouts,
    // Crossing cuts have no common coarsest observed layout. Use document order.
    defaultUnits: consistent ? (nested ? layouts[0] : members[0].units) : null};
}

// A provisional word can also have been selected by the repeated-expression
// model. Its exact spelling and reading identify the dictionary decision.
function provisionalGroups(doc, edits) {
  const byPair = new Map();
  for (const row of doc.sentences) {
    if (!["draft", "boundary_review"].includes(row.status)) continue;
    for (const unit of row.units ?? []) {
      if (!unit.provisional_b || !unit.reading) continue;
      const {start, end, surface, reading} = unit;
      if (row.tentative_boundary?.joins?.some(join => join.cut === start || join.cut === end)) continue;
      const provisional = [surface, reading];
      const id = JSON.stringify(provisional);
      if (!byPair.has(id)) byPair.set(id, {surface, provisional, members: [],
        layouts: [[unit]], defaultUnits: [unit], suggestedLayouts: []});
      const group = byPair.get(id);
      const option = readingSplits(unit, "bulk").find(option => option.kind === "provisional_b");
      if (option && !group.suggestedLayouts.length) group.suggestedLayouts.push({parts: option.parts, existingCuts: []});
      const prefix = doc.number + ":" + row.number + ":" + start;
      const key = prefix + ":provisional-b";
      group.members.push({sentence: row.number, span: [start, end], key, units: [unit], edit: edits.get(key)});
      // Keep an in-progress standalone split editable across the UI upgrade.
      if (edits.has(prefix + ":split") || edits.has(prefix) ||
          edits.has(prefix + ":" + JSON.stringify({split: start, choice: null}))) group.standalone = true;
    }
  }
  return [...byPair.values()];
}

// Number the original document once, before hiding/skipping rows or detaching
// individual occurrences. Only the stable group identities go into issues.
export function numberedGroups(doc, edits) {
  const linked = new Map();
  if (doc.state !== "bulk") return linked;
  const order = new Map(doc.sentences.map((row, i) => [row.number, i]));
  const compare = (a, b) => order.get(a.sentence) - order.get(b.sentence) || a.span[0] - b.span[0];
  const groups = provisionalGroups(doc, edits);
  const empty = new Map();
  for (const entry of doc.repeated_expressions ?? []) {
    const group = repeatedGroup(doc, entry, edits);
    // A manual skip can hide the first occurrence, but cannot renumber later groups.
    const original = group.members.length < entry.occurrences.length && edits.size
      ? repeatedGroup(doc, entry, empty) : group;
    groups.push({...group, positions: original.members});
  }
  const numbered = groups.flatMap(group => {
    const positions = group.positions ?? group.members;
    return positions.length > 1 ? [{group, first: positions.reduce((a, b) => compare(a, b) <= 0 ? a : b)}] : [];
  }).sort((a, b) => compare(a.first, b.first));
  for (const [i, {group}] of numbered.entries()) {
    if (group.standalone || (group.members.length < 2 && !group.members.some(member => member.edit))) continue;
    for (const member of group.members) {
      // Keep skipped copies in sync in case they are restored before submission.
      if (["skip", "exclude"].includes(edits.get(doc.number + ":" + member.sentence + ":scope")?.op)) continue;
      linked.set(member.sentence + ":" + member.span[0], {group, member, number: i + 1});
    }
  }
  return linked;
}

export function repeatedUnits(group, member) {
  return member.edit?.units ?? (group.provisional ? member.units : group.defaultUnits) ?? member.units;
}

// Reuse kana offsets only for the same whole reading. Current boundaries
// take priority over earlier choices and the original document layouts.
export function linkedLayoutAtCuts(units, layouts, cuts, history) {
  const chars = [...units.map(u => u.surface).join("")];
  const kana = units.map(u => u.reading ?? "").join("");
  const offsets = {};
  for (const layout of layouts) {
    Object.assign(offsets, rememberRangeReadings(layout).cuts[kana]);
  }
  Object.assign(offsets, history?.cuts[kana], rememberRangeReadings(units).cuts[kana]);
  const edges = [0, ...cuts, chars.length];
  offsets[0] = 0;
  if (cuts.some((cut, i) => offsets[cut] == null || offsets[cut] < offsets[edges[i]] || offsets[cut] > kana.length)) {
    return null;
  }
  return edges.slice(1).map((end, i) => ({
    surface: chars.slice(edges[i], end).join(""),
    reading: kana.slice(offsets[edges[i]], offsets[end]) || null,
  }));
}

export function learnedBoundaryGroup(doc, row, choice, edits) {
  const units = unitsIn(row, choice.span);
  if (units[0]?.start !== choice.span[0] || units.at(-1)?.end !== choice.span[1]) return null;
  const key = doc.number + ":" + row.number + ":" + choice.span[0] + ":repeated";
  const member = {sentence: row.number, span: choice.span, key, units, edit: edits.get(key)};
  const group = {learned: true, loop: choice.loop, contextual: choice.contextual, surface: units.map(unit => unit.surface).join(""), defaultUnits: units,
    members: [member], layouts: [units, ...choice.alternatives], suggestedLayouts: []};
  return {group, member};
}

export function repeatedReadingCandidates(layouts, start, end, base) {
  const readings = new Map();
  for (const layout of layouts) {
    let offset = 0;
    for (const part of layout) {
      const left = offset;
      offset += [...part.surface].length;
      if (left !== start || offset !== end) continue;
      for (const choice of part.choices ?? []) {
        if (!readings.has(choice.reading)) readings.set(choice.reading, choice);
      }
      if (part.reading && !readings.has(part.reading)) {
        readings.set(part.reading, {reading: part.reading, ruby: part.ruby ?? []});
      }
    }
  }
  const preferred = base ?? readings.keys().next().value;
  return {preferred, choices: [...readings.values()]};
}

// Translate between sentence offsets in the issue and character offsets shared by peers.
export function repeatedReviewOffsets(member) {
  const selected = new Set();
  if (member.edit?.op === "mark_group") {
    for (const [start, end] of member.edit.marks ?? [member.span]) {
      for (let i = start; i < end; i++) selected.add(i - member.span[0]);
    }
  }
  return selected;
}

function reviewParts(units, selected) {
  const parts = [];
  let start = 0;
  for (const unit of units) {
    const end = start + [...unit.surface].length;
    const marked = selected.has(start);
    // A new boundary can divide selected text, but a merge must not enlarge it.
    for (let i = start + 1; i < end; i++) if (selected.has(i) !== marked) return null;
    if (marked) parts.push([start, end]);
    start = end;
  }
  return parts;
}

function repeatedOperation(doc, group, member, units, individual, marks = []) {
  return {
    op: marks.length ? "mark_group" : "replace_range", doc: doc.number, sentence: member.sentence, span: member.span,
    ...(group.learned ? {learned_boundary: true} :
      group.provisional ? {provisional_b: group.provisional, individual} : {group: group.surface, individual}),
    ...(marks.length && !group.learned ? {marks: marks.map(span => span.map(pos => member.span[0] + pos))} : {}),
    units: units.map(({surface, reading = null}) => ({surface, reading})),
  };
}

export function linkedMembers(group) {
  return group.members.filter(item => !item.edit?.individual && !item.candidateSplit);
}

export function repeatedChanges(doc, group, member, units, individual = member.edit?.individual ?? false,
                                offsets = repeatedReviewOffsets(member)) {
  const marks = reviewParts(units, offsets);
  if (!marks) return null;
  const selected = individual ? [member] : linkedMembers(group);
  const before = repeatedUnits(group, member);
  let history = member.edit?.linkedHistory;
  if (!group.learned && !group.provisional && units.length < before.length) {
    history = rememberRangeReadings(before, structuredClone(history));
  }
  return selected.map(item => {
    const operation = repeatedOperation(doc, group, item, units, individual, marks);
    if (history) operation.linkedHistory = history;
    return [item.key, operation];
  });
}

// Keep each displayed layout in the browser so undo restores the previous edits,
// even when two occurrences initially had different readings or boundaries.
export function toggleRepeatedReview(doc, group, member) {
  const individual = Boolean(member.edit?.individual);
  const selected = individual ? [member] : linkedMembers(group);
  const mark = member.edit?.op !== "mark_group";
  return selected.map(item => {
    const parts = repeatedUnits(group, item);
    const reset = !mark && !individual && repeatedSignature(parts) === repeatedSignature(group.defaultUnits ?? item.units);
    const operation = repeatedOperation(doc, group, item, parts, individual);
    if (mark) operation.op = "mark_group";
    return [item.key, reset ? null : operation];
  });
}

function repeatedSignature(units) {
  return JSON.stringify(units.map(unit => [unit.surface, unit.reading]));
}

export function rejoinRepeated(doc, group, member) {
  const peers = linkedMembers(group);
  const shared = peers.length ? repeatedUnits(group, peers[0]) : null;
  const baseline = group.defaultUnits ?? member.units;
  const units = shared && peers.every(peer => repeatedSignature(repeatedUnits(group, peer)) === repeatedSignature(shared))
    ? shared : baseline;
  const marks = peers.length ? reviewParts(units, repeatedReviewOffsets(peers[0])) ?? [] : [];
  const current = reviewParts(repeatedUnits(group, member), repeatedReviewOffsets(member));
  const edit = !marks.length && repeatedSignature(units) === repeatedSignature(baseline) ? null :
    repeatedOperation(doc, group, member, units, false, marks);
  if (edit && units === shared && peers[0].edit?.linkedHistory) edit.linkedHistory = peers[0].edit.linkedHistory;
  return {
    units,
    changed: JSON.stringify(marks) !== JSON.stringify(current) ||
      repeatedSignature(units) !== repeatedSignature(repeatedUnits(group, member)),
    edit,
  };
}

export function repeatedDefaults(doc, group) {
  if (group.members.length < 2 || !group.defaultUnits) return [];
  const original = repeatedSignature(group.defaultUnits);
  return group.members.filter(member => !member.edit && !member.candidateSplit && repeatedSignature(member.units) !== original)
    .map(member => repeatedOperation(doc, group, member, group.defaultUnits, false));
}

// Keep stored votes and issue identifiers exact. Fold only active registrations.
export function registrationKey(surface, reading) {
  return JSON.stringify([surface.replace(/[A-Za-zＡ-Ｚａ-ｚ]/gu, c => c.normalize("NFKC").toLowerCase()), reading]);
}

// The document can predate a registration. Keep its original cue for a later deactivation.
export function dictionaryMismatch(unit, pairs) {
  if (unit.dictionary_mismatch && !pairs.has(registrationKey(unit.surface, unit.reading))) {
    return unit.dictionary_mismatch;
  }
}

export function candidateKey(entry) {
  return JSON.stringify([entry.surface, entry.reading]);
}

// Only use exact form/reading pairs with a unique active dictionary headword.
export function registeredHeadwords(history) {
  const forms = new Map();
  for (const entry of history) {
    if (entry.disabled || !entry.inflections) continue;
    for (const [surface, reading] of [[entry.surface, entry.reading], ...entry.inflections]) {
      const key = candidateKey({surface, reading});
      const previous = forms.get(key);
      forms.set(key, previous === null || (previous && candidateKey(previous) !== candidateKey(entry)) ? null : entry);
    }
  }
  return forms;
}

export function registrationStillUsed(entry, units, headwords) {
  if (entry.kind !== "registered" || !entry.review_registered || !entry.span) return true;
  const [start, end] = entry.usage_span ?? entry.span;
  const unit = units?.find(part => part.start === start);
  if (!unit) return false;
  if (unit.end === end) return true;
  // Older documents only stored the stem span, before ending attachment.
  const base = !entry.usage_span && headwords.get(candidateKey(entry));
  return Boolean(base && base.surface !== entry.surface && unit.surface.startsWith(entry.surface) &&
    /^[ぁ-ゖー]+$/u.test(unit.surface.slice(entry.surface.length)));
}

export function readingAdditionMatches(entry, edit) {
  if (!entry.reading_addition || !edit) return true;
  // A split operation carries the original whole reading for validation.
  // It cannot support a reading addition for any of the resulting pieces.
  if (["split_dictionary_candidate", "split_reading", "mark_group"].includes(edit.op)) return false;
  if (edit.op === "replace_units" || edit.op === "replace_range") {
    const [start, end] = entry.span;
    let cursor = edit.op === "replace_range" ? edit.span[0] : 0;
    return edit.units.some(unit => {
      const offset = cursor;
      cursor += [...unit.surface].length;
      return offset === start && cursor === end && unit.surface === entry.surface && unit.reading === entry.reading;
    });
  }
  return edit.op !== "clear" && edit.reading === entry.reading;
}

// A saved proposal participates only when its row is restored in this session.
export function votingDocuments(docs, edits) {
  return docs.map(doc => ({
    ...doc,
    skipped: doc.skipped && edits.get(doc.number + ":0:scope")?.op !== "unskip",
    sentences: doc.sentences.map(row =>
      row.status.startsWith("skip_") && edits.get(doc.number + ":" + row.number + ":scope")?.op === "unskip"
        ? restoredSentence(row) : row)
  }));
}

export function restoredSentence(sentence) {
  return {...availableRow(sentence), status: sentence.status_before_skip ??
    sentence.restorable?.status ?? (sentence.units ? "draft" : "boundary_review")};
}

export function dictionaryVotes(docs, include = () => true) {
  const candidates = new Map();
  for (const doc of [...docs].sort((a, b) => a.number - b.number)) {
    for (const row of doc.sentences) {
      if (row.status !== "draft" || doc.skipped) continue;
      for (const entry of row.dictionary ?? []) {
        if (entry.kind !== "candidate" || !include(doc, row, entry)) continue;
        const key = candidateKey(entry);
        if (!candidates.has(key)) candidates.set(key, new Map());
        const votes = candidates.get(key);
        if (!votes.has(doc.number)) votes.set(doc.number, new Map());
        const decision = entry.decision;
        const {lemma, reading, pos} = decision.proposal ?? {};
        const signature = JSON.stringify([lemma, reading, pos, decision.register !== false]);
        const decisions = votes.get(doc.number);
        if (!decisions.has(signature)) decisions.set(signature, {...decision, reasons: new Set()});
        if (entry.reading_addition) decisions.get(signature).addition = true;
        decisions.get(signature).reasons.add(decision.reason);
      }
    }
  }
  return new Map([...candidates].map(([key, documents]) => {
    const counts = new Map(), fallbacks = new Map();
    for (const decisions of documents.values()) {
      if (decisions.size !== 1) continue;
      const [signature, {proposal, register}] = decisions.entries().next().value;
      if (!proposal) continue;
      // Rejections supply a form for manual overrides, never a positive vote.
      const tally = register === false ? fallbacks : counts;
      const count = (tally.get(signature)?.count ?? 0) + 1;
      tally.set(signature, {proposal, count});
    }
    const [best, second] = [...counts.values()].sort((a, b) => b.count - a.count);
    const fallback = [...fallbacks.values()].sort((a, b) => b.count - a.count)[0];
    const proposal = best && best.count !== second?.count ? best.proposal : best ? null : fallback?.proposal ?? null;
    return [key, {documents, proposal,
                  enabled: Boolean(best && best.count * 2 > documents.size)}];
  }));
}

const sameProposal = (left, right) => left && right && JSON.stringify([left.lemma, left.reading, left.pos]) ===
  JSON.stringify([right.lemma, right.reading, right.pos]);

export function freezeDictionaryVotes(votes, docs) {
  const revisions = new Map(docs.map(doc => [doc.number, doc.revision]));
  return Object.fromEntries([...votes].map(([key, vote]) => [key, {
    enabled: vote.enabled,
    proposal: vote.proposal,
    support: [...vote.documents].filter(([number, decisions]) => revisions.has(number) && decisions.size === 1 &&
      sameProposal(decisions.values().next().value.proposal, vote.proposal))
      .map(([doc]) => ({doc, revision: revisions.get(doc)}))
  }]));
}

export const isAnnotationEdit = op =>
  isReviewRangeEdit(op.op) || ["replace_range", "replace_units", "reading", "split_reading", "keep_kana_boundary", "resolve_boundary",
    "split_dictionary_candidate", "join_dictionary_boundaries", "revert"].includes(op.op);

export function reviewMarkKey(doc, sentence, start, action, layout) {
  return doc + ":" + sentence + ":" + start + ":" + action.slice(5) + "-review" +
    (layout ? ":" + JSON.stringify(layout) : "");
}

// The issue contains the selected partition only. Recover its editor key so a
// later boundary toggle can hide and restore the correct reading.
function returnedLayout(doc, row, [start, end], ops, groups) {
  const join = row.tentative_boundary?.joins?.find(({cut}) => start <= cut && cut <= end);
  if (join) return {rule: join.rule, join: start < join.cut && join.cut < end};
  const cuts = ops.find(op => op.op === "join_dictionary_boundaries")?.cuts.filter(cut => start < cut && cut < end);
  if (cuts?.length) return {dictionary: cuts.sort((a, b) => a - b)};
  const unit = row.units?.find(unit => unit.start <= start && end <= unit.end);
  if (!unit) return;
  const split = ops.find(op => op.op === "split_reading" && op.span[0] === unit.start);
  if (split) return {split: unit.start, choice: split.choice, ...(split.cuts ? {cuts: split.cuts} : {})};
  if (groups.get(row.number + ":" + unit.start)?.group.provisional) {
    const parts = ops.find(op => op.provisional_b && op.span[0] === unit.start)?.units;
    return {provisional: unit.start, cuts: parts ? splitOffsets(parts) : []};
  }
  const options = readingSplits(unit, doc.state);
  if (options.length && !(doc.state === "bulk" && isDictionaryCandidateUnit(row, unit) &&
      !options.some(option => option.required) && [...unit.surface].length > 1)) {
    return {split: unit.start, choice: null};
  }
}

// Only trust replay positions in the verified issue on the exact revision
// checked by the importer. Keep conflicting proposals visible for manual review.
export function returnedSession(original, item, doc) {
  const {number, revision, state} = doc;
  if (number !== item.doc || !["bulk", "detail", "completed"].includes(state)) {
    throw new Error("この文書は現在編集できません。");
  }
  const session = {id: crypto.randomUUID(), phase: "active", returnOf: original.submission,
    mode: state === "completed" ? "completed" : "in-progress", queue: state === "detail" ? "detail" : "bulk",
    docs: [{number, revision}], editors: [], boundaryJoins: [], unapplied: []};
  const approval = original.operations.find(op => op.doc === number && ["approve_details", "approve_bulk"].includes(op.op));
  session.reclassify = approval?.reclassify ?? [];
  session.acceptPos = {[number]: (approval?.accept_pos ?? []).filter(id =>
    doc.sentences.some(row => row.detail?.some(item => item.approval_id === id)))};
  const edits = new Map(), bySentence = new Map();
  const save = (key, op) => edits.set(key, {...op, replayBase: editReplayBase(doc, op)});
  original.operations.forEach((op, i) => {
    if (op.doc !== number || ["approve_details", "approve_bulk"].includes(op.op)) return;
    if (revision !== item.revision || !item.replay.includes(i) || op.private_comment || op.override_ranges) {
      session.unapplied.push(op);
      return;
    }
    if (!bySentence.has(op.sentence)) bySentence.set(op.sentence, []);
    bySentence.get(op.sentence).push(op);
  });
  const groups = numberedGroups(doc, edits);
  for (const [sentence, ops] of bySentence) {
    const scope = number + ":" + (sentence ?? 0) + ":";
    const row = availableRow(sentenceIn(doc, sentence));
    for (const op of ops) {
      const key = scope + op.span?.[0];
      switch (op.op) {
        case "skip": case "unskip": case "exclude": save(scope + "scope", op); break;
        case "replace_units": save(scope + "line", op); break;
        case "review_comment": save(scope + "review-comment", op); break;
        case "replace_range": case "mark_group":
          save(key + (op.provisional_b ? ":provisional-b" : op.group || op.learned_boundary ? ":repeated" : ":review-range"), op);
          break;
        case "split_reading": case "split_dictionary_candidate": case "keep_kana_boundary":
          save(key + ":split", op);
          break;
        case "join_dictionary_boundaries":
          for (const cut of op.cuts) save(scope + cut + ":dictionary-join", {...op, cuts: [cut]});
          break;
        case "resolve_boundary":
          if (op.join && !session.boundaryJoins.includes(op.rule)) session.boundaryJoins.push(op.rule);
          break;
        case "reading": case "clear": case "mark_kana": case "mark_number": case "mark_symbol": {
          const layout = returnedLayout(doc, row, op.span, ops, groups);
          const id = op.op.startsWith("mark_") ? reviewMarkKey(number, sentence, op.span[0], op.op, layout)
            : key + (layout ? ":" + JSON.stringify(layout) : "");
          save(id, layout ? {...op, layout} : op);
          break;
        }
        default: session.unapplied.push(op);
      }
    }
  }
  session.edits = [...edits];
  if (state === "bulk") {
    const votes = dictionaryVotes(votingDocuments([doc], edits));
    const review = original.dictionary_review;
    session.dictionaryDecisions = freezeDictionaryVotes(votes, session.docs);
    session.dictionaryDisabled = review?.disabled ?? [];
    for (const [key, decision] of Object.entries(session.dictionaryDecisions)) {
      decision.enabled = session.reclassify.includes(key) || Boolean(review?.enabled && Object.hasOwn(review.enabled, key) &&
        (sameProposal(review.enabled[key], decision.proposal) || !review.enabled[key] && !decision.proposal));
    }
  }
  return session;
}

export function prepareSubmission(session, selected, edits, candidateKeys = new Set(), votes = new Map()) {
  const commenting = new Set(edits.filter(op => op.op === "review_comment").map(op => op.doc + ":" + op.sentence));
  const pending = edits.filter(op => selected.has(op.doc) &&
    !(isAnnotationEdit(op) && commenting.has(op.doc + ":" + op.sentence)));
  if (session.mode === "in-progress") {
    for (const doc of session.docs) {
      if (selected.has(doc.number)) pending.push({op: session.queue === "detail" ? "approve_details" : "approve_bulk",
                                                doc: doc.number});
    }
  }
  const excluded = pending.filter(op => op.op === "exclude");
  const operations = pending.filter(op => op.op === "exclude" || !excluded.some(item => item.doc === op.doc &&
    (!item.sentence || item.sentence === op.sentence)));
  if (!operations.length || operations.length > 3000) throw new Error("1件以上、3000件以下の操作を選んでください。");
  const revisions = Object.fromEntries(session.docs.filter(doc => operations.some(op => op.doc === doc.number))
    .map(doc => [doc.number, doc.revision]));
  const privateNotes = {};
  const payload = {
    format: "ja-yomi-review-issue-v1",
    submission: crypto.randomUUID(),
    ...(session.returnOf ? {return_of: session.returnOf} : {}),
    revisions,
    operations: operations.map(operation => {
      if (operation.op === "mark_group") {
        const {doc, sentence, span, group, individual} = operation;
        if (operation.learned_boundary) return {op: "mark_group", doc, sentence, span, learned_boundary: true};
        return {op: "mark_group", doc, sentence, span, group, individual,
          ...(operation.marks ? {marks: operation.marks, units: operation.units} : {})};
      }
      if (operation.op === "approve_details" && session.acceptPos?.[operation.doc]?.length)
        return {...operation, accept_pos: session.acceptPos[operation.doc]};
      if (operation.op === "review_comment") return operation;
      const {comment, override, linkedHistory, ...publicOperation} = operation;
      const reference = [operation.doc, operation.sentence].join(":");
      if (comment || override) privateNotes[reference] = {comment, override};
      if (comment) publicOperation.private_comment = true;
      if (override) publicOperation.override_ranges = override.ranges;
      return publicOperation;
    }),
  };
  if (session.mode === "in-progress" && session.queue !== "detail" && (candidateKeys.size || votes.size)) {
    payload.dictionary_review = {disabled: (session.dictionaryDisabled ?? []).filter(key => candidateKeys.has(key))};
    if (votes.size) {
      const enabled = {}, support = {};
      for (const [key, submitted] of votes) {
        const vote = session.dictionaryDecisions?.[key] ?? submitted;
        if (!(session.dictionaryOverrides?.[key] ?? vote.enabled)) continue;
        if (session.reclassify?.includes(key)) {
          for (const op of payload.operations) {
            if (op.op === "approve_bulk" && [...(submitted.documents.get(op.doc)?.values() ?? [])].some(d => d.addition))
              (op.reclassify ??= []).push(key);
          }
          continue;
        }
        enabled[key] = vote.proposal;
        const locallySupported = [...submitted.documents.values()].some(decisions =>
          [...decisions.values()].some(decision => sameProposal(decision.proposal, vote.proposal)));
        if (vote.proposal && !locallySupported && vote.support?.length) support[key] = vote.support;
      }
      payload.dictionary_review.enabled = enabled;
      if (session.dictionaryDecisions) payload.dictionary_review.support = support;
    }
  }
  return {payload, privateNotes};
}
