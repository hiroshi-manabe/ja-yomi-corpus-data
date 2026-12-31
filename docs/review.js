import {alwaysHighlightReading, allocateRangeReadings, allowsNoReading, digitRun, hiragana, indexedSearch, katakana, parseUnits, printUnits,
  rememberRangeReadings, repartitionDetail, requiresReading, searchMatcher, surfaceText, validReading} from "./syntax.js?v=numeric-ruby";
import {insideNamePart, nameDisplay, selectCandidateReading, allocateCandidateSplit, candidateSplitState, candidateKey, registrationKey, registeredHeadwords, registrationStillUsed, dictionaryDeclineVersion, dictionaryEntryVersion, dictionaryHistoryVersions,
  dictionaryMismatch, dictionaryPendingVersion, dictionaryVotes, editReplayBase, editorReplayEdit, freezeDictionaryVotes,
  firstMissingRuby, isAnnotationEdit, isDictionaryCandidateUnit, isReviewRangeEdit, missingRequiredRuby, reviewMarkOperation,
  openSessionStore, prepareSubmission, readingAdditionMatches, readingSplits, readingSplitEdit, splitOffsets,
  reconcileSubmissions, replaySession, restoredSentence, staleDocuments, votingDocuments,
  learnedBoundaryGroup, linkedLayoutAtCuts, linkedMembers, numberedGroups, rejoinRepeated, repeatedChanges, repeatedDefaults, repeatedGroup, repeatedReadingCandidates, repeatedReviewOffsets, repeatedUnits, toggleRepeatedReview,
  pendingReturn, returnedReviewState, returnedScope, returnedSession, reviewMarkKey, submissionReservation} from "./review-sessions.js?v=numeric-ruby";

const $ = id => document.getElementById(id);
const reader = $("reader");
const controls = ["size", "font", "scale", "spaces", "highlight", "changed", "hide-skipped", "hide-excluded"];
const notes = {
  skip_url: "スキップ（URL）",
  skip_email: "スキップ（メールアドレス）",
  skip_alphabet: "スキップ（英字など）",
  skip_source: "スキップ（原文）",
  skip_masking: "スキップ（伏せ字）",
  boundary_review: "区切りの確認が必要",
};
const readingConventions = new Map([
  ["礼拝", "仏教では「らいはい」、キリスト教やイスラム教では「れいはい」。"],
  ["競売", "裁判所の手続きでは「けいばい」。一般には「きょうばい」とも読む。"],
  ["遺言", "法律実務では「いごん」と読むことがある。法律の話でも「ゆいごん」は使われる。"],
  ["口腔", "医科・歯科では「こうくう」。生物学などでは「こうこう」とも読む。"],
  ["抜糸", "一般には「ばっし」。歯科では「抜歯」と区別して「ばついと」と読むことがある。"],
  ["化生", "仏教では「けしょう」、病理学では「かせい」。"],
  ["開眼", "仏像や位牌の供養では「かいげん」、視力を得る意味では「かいがん」。"],
  ["母子", "「ぼし」「ははこ」とも読む。「おやこ」と読む例もある。"],
  ["父子", "通常は「ふし」。文章によっては「おやこ」とも読む。"],
  ["供花", "葬儀では通常「きょうか」。仏前に供える花は「くげ」とも読む。"],
  ["御影堂", "寺院によって読みが異なる。西本願寺は「ごえいどう」、知恩院は「みえいどう」。"],
  ["血脈", "仏教で教えや戒を受け継ぐ系譜やその証書は「けちみゃく」。"],
  ["生花", "池坊のいけばなの様式名は「しょうか」。"],
  ["雲母摺", "浮世絵などの摺りの技法は「きらずり」。"],
  ["注ぐ", "酒や茶を器に入れるときは「つぐ」「そそぐ」とも読む。「川が海に注ぐ」「力を注ぐ」「視線を注ぐ」は「そそぐ」。"],
]);
const readingConventionForms = {
  母子: "母子(?!家庭|健康手帳)",
  父子: "父子(?!家庭|相伝)",
  注ぐ: "(?<pour>(?<!降り|ふり)注(?:[がぎぐげ]|ごう|い[だで]))",
};
const readingConventionPattern = new RegExp([...readingConventions.keys()]
  .map(word => readingConventionForms[word] ?? word).join("|"), "gu");
const voiceGroups = "カガ キギ クグ ケゲ コゴ サザ シジ スズ セゼ ソゾ タダ チヂ ツヅ テデ トド ハバパ ヒビピ フブプ ヘベペ ホボポ".split(" ");
const escapedKey = "ja-yomi-review-v1";
const previewKey = escapedKey + "-preview:" + new URL("./", import.meta.url).pathname;
const perPage = 200;
let mode = "in-progress", queue = "bulk", renderVersion = 0;
let completedScrollTop = 0, completedScrollTimer;
let selectionStartEdited = false;
let showSearch = null, searchQuery = "", preferences = {}, index, notesURL;
let searchPage = 0, searchVersion = 0, searchTimer, composingQuery = false;
const selected = new Set(), documents = new Map(), edits = new Map(), editors = new Map();
let renderedDocuments = new Map();
let activeDictionaryPairs = new Set();
let headwords = new Map();
const dictionaryRefreshers = new WeakMap();
const showAllDocuments = new Set();
const showFullDetailDocuments = new Set();
const showFullSearchDocuments = new Set();
let sessionStore, sessions = [], activeSession, preparedId, pendingNavigation, positionTimer, reviewLoaded = false;
let selectedDictionaryVotes = new Map();
let historyOpen = false, historyPreparing = false, issuePreparing = false;
let issueVisit, refreshingSubmissions = false, latestRevisions;
const issueVisitKey = escapedKey + "-issue-visit:" + new URL("./", import.meta.url).pathname;
const historyIssueFormat = "ja-yomi-dictionary-history-issue-v1";

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

function button(text, action, title = text) {
  const node = element("button", text);
  node.type = "button";
  node.title = title;
  node.addEventListener("click", action);
  return node;
}

const japaneseSpace = /(?<=[\p{Script=Han}\p{Script=Hiragana}\p{Script=Katakana}ーｰ々〻ゝゞヽヾ])[\t\p{Zs}]+(?=[\p{Script=Han}\p{Script=Hiragana}\p{Script=Katakana}ーｰ々〻ゝゞヽヾ])/gu;

function japaneseSpaceOffsets(text) {
  return new Set([...text.matchAll(japaneseSpace)].flatMap(match => {
    const start = [...text.slice(0, match.index)].length;
    return [...match[0]].map((_, offset) => start + offset);
  }));
}

function hiraganaLookalikeOffsets(text) {
  const chars = [...text], offsets = new Set();
  const katakanaChar = /\p{Script=Katakana}/u;
  for (const [index, char] of chars.entries()) {
    if ("へべぺ".includes(char) &&
        (katakanaChar.test(chars[index - 1] ?? "") || katakanaChar.test(chars[index + 1] ?? ""))) {
      offsets.add(index);
    }
  }
  return offsets;
}

function hiraganaLookalike(char) {
  const wrapper = element("span", char, "kana hiragana-lookalike");
  const label = 'ひらがなの「' + char + '」';
  const marker = button(undefined, event => {
    event.stopPropagation();
    marker.setAttribute("aria-expanded", String(marker.getAttribute("aria-expanded") !== "true"));
  }, label);
  marker.className = "hiragana-marker";
  marker.setAttribute("aria-label", label);
  marker.setAttribute("aria-expanded", "false");
  marker.addEventListener("blur", () => marker.setAttribute("aria-expanded", "false"));
  wrapper.append(marker);
  return wrapper;
}

function nameSearchMark(verified, start, end) {
  const mark = element("span", undefined, "name-search-range");
  mark.classList.toggle("unverified", !verified);
  mark.classList.toggle("range-start", start);
  mark.classList.toggle("range-end", end);
  mark.title = verified === "wikipedia" ? "Wikipediaの人名用例が一致" :
    verified === "known" ? "著名人判定（検索なし）" : verified ? "人名検索で読みを確認" : "人名検索で読みを確認できませんでした";
  return mark;
}

function groupText(text, start, sentence) {
  const spans = sentence.nameRanges;
  if (!spans?.length || !text) return sourceCharacters(text, start, sentence);
  const chars = [...text], end = start + chars.length;
  const fragment = document.createDocumentFragment();
  const slice = (a, b) => sourceCharacters(chars.slice(a - start, b - start).join(""), a, sentence);
  let cursor = start;
  for (const [left, right, verified] of spans) {
    const a = Math.max(left, start), b = Math.min(right, end);
    if (a >= b) continue;
    const mark = nameSearchMark(verified, a === left, b === right);
    mark.append(slice(a, b));
    fragment.append(slice(cursor, a), mark);
    cursor = b;
  }
  fragment.append(slice(cursor, end));
  return fragment;
}

function sourceCharacters(text, originalOffset, {highlightedSpaces, hiraganaLookalikes}) {
  const fragment = document.createDocumentFragment();
  for (const part of text.match(/[\t\p{Zs}]|[\p{Script=Hiragana}\p{Script=Katakana}ー]+|[^\t\p{Zs}\p{Script=Hiragana}\p{Script=Katakana}ー]+/gu) || []) {
    if (/^[\t\p{Zs}]$/u.test(part)) {
      const marker = element("span", undefined, "source-space");
      marker.title = "原文の空白";
      marker.classList.toggle("japanese-space", highlightedSpaces.has(originalOffset));
      marker.append(element("span", part));
      fragment.append(marker);
    } else if (hiraganaLookalikes.size && /[へべぺ]/u.test(part)) {
      let offset = originalOffset;
      for (const piece of part.split(/([へべぺ])/u).filter(Boolean)) {
        fragment.append(hiraganaLookalikes.has(offset) && /^[へべぺ]$/u.test(piece)
          ? hiraganaLookalike(piece) : element("span", piece, "kana"));
        offset += [...piece].length;
      }
    } else {
      fragment.append(element("span", part, /^[\p{Script=Hiragana}\p{Script=Katakana}ー]/u.test(part) ? "kana" : "nonkana"));
    }
    originalOffset += [...part].length;
  }
  return fragment;
}

function readingConventionMatches(text, units = []) {
  const points = [];
  for (const match of text.matchAll(readingConventionPattern)) {
    const word = match.groups.pour ? "注ぐ" : match[0];
    if (word === "生花" && !/池坊/u.test(text) && !/^生花(?:正風体|新風体)/u.test(text.slice(match.index))) continue;
    const start = [...text.slice(0, match.index)].length;
    const end = start + [...match[0]].length;
    if (match.groups.pour && !units.some(unit => unit.start === start && unit.end >= end)) continue;
    points.push({word, start, end});
  }
  return points;
}

function renderSourceText(text, start, sentence) {
  const points = sentence.readingPoints;
  const anchors = sentence.detailSearchAnchors;
  if (!points.length && !anchors.size) return groupText(text, start, sentence);
  const fragment = document.createDocumentFragment();
  const chars = [...text];
  const end = start + chars.length;
  let cursor = start;
  const slice = (from, to) => {
    const content = document.createDocumentFragment();
    let offset = from;
    const append = end => {
      content.append(groupText(chars.slice(offset - start, end - start).join(""), offset, sentence));
      offset = end;
    };
    for (const cut of anchors.keys()) {
      if (from >= cut || cut > to) continue;
      append(cut);
      anchors.set(cut, content.lastElementChild);
    }
    append(to);
    return content;
  };
  for (const point of points) {
    const from = Math.max(start, point.start), to = Math.min(end, point.end);
    if (from >= to) continue;
    const mark = element("span", undefined, "stage-change");
    mark.title = readingConventions.get(point.word);
    mark.append(slice(from, to));
    if (to === point.end) point.anchor = mark;
    fragment.append(slice(cursor, from), mark);
    cursor = to;
  }
  fragment.append(slice(cursor, end));
  return fragment;
}

function activeEntries() {
  if (mode === "archive") return index.documents.filter(doc => doc.skipped || doc.state === "excluded");
  const state = mode === "completed" ? "completed" : queue;
  return index.documents.filter(doc => doc.state === state && !doc.skipped);
}

function selectableEntries(entries = activeEntries()) {
  return entries.filter(doc => doc.state !== "excluded" && !reserved(doc.number));
}

function pickerEntries() {
  const entries = activeEntries();
  if (activeSession?.search) return entries.filter(doc => Object.hasOwn(activeSession.search.matches, doc.number));
  return showSearch ? entries.filter(doc => showSearch.has(doc.number)) : entries;
}

function searchPageEntries() {
  return pickerEntries().slice(searchPage * perPage, (searchPage + 1) * perPage);
}

function displayNumber(number) {
  return index.documents.find(doc => doc.number === number)?.display_number ?? number;
}

function firstReadingCue(doc, sentence, unit) {
  const cue = index.first_reading_cues?.[`${doc.number}:${sentence.number}:${unit.start}`];
  // The index stores only the start offset, which a new split or join can reuse.
  if (cue && sentence.units?.some(original => original.start === unit.start && original.end === unit.end &&
      original.surface === unit.surface && original.reading === unit.reading)) return cue;
}

function readingOmissionCue(doc, sentence, unit) {
  const cue = index.reading_omission_cues?.[`${doc.number}:${sentence.number}:${unit.start}:${unit.end}`];
  return cue?.reading === unit.reading ? cue?.candidates : undefined;
}

function unitsForDisplay(doc, sentence) {
  const defaults = index.contextual_reading_defaults;
  if (doc.state !== "bulk" || !sentence.units) return sentence.units;
  const reason = "Reading differs from prepared Sudachi";
  return sentence.units.map(unit => {
    if (!unit.changes.includes(reason) || !unit.reading ||
        (unit.blind_confirmation !== unit.reading &&
         !sentence.known_names?.some(name => name.kind === "wikipedia" &&
           name.parts.some(([a, b, kana]) => a === unit.start && b === unit.end && kana === unit.reading)) &&
         defaults?.[`${doc.number}:${sentence.number}:${unit.start}:${unit.end}`] !== unit.reading)) return unit;
    return {...unit, changes: unit.changes.filter(change => change !== reason)};
  });
}

function loadDoc(number, revision = index.documents.find(doc => doc.number === number)?.revision) {
  const key = number + ":" + revision;
  if (!documents.has(key)) {
    const request = fetch("documents/" + number + ".json?rev=" + encodeURIComponent(revision)).then(response => {
      if (!response.ok) throw new Error("文書 " + displayNumber(number) + " を読み込めませんでした。");
      return response.json();
    }).then(doc => {
      if (doc.revision !== revision) throw new Error("文書 " + displayNumber(number) + " が更新されました。ページを再読み込みしてください。");
      return doc;
    }).catch(error => {
      documents.delete(key);
      throw error;
    });
    documents.set(key, request);
  }
  return documents.get(key);
}

function notice(message = "") {
  for (const id of ["session-notice", "bottom-session-notice"]) {
    $(id).textContent = message;
    $(id).hidden = !message;
  }
}

function savePreferences(values) {
  if (!sessionStore?.writable) return;
  preferences = {...preferences, ...values};
  try { localStorage.setItem(previewKey, JSON.stringify(preferences)); } catch {}
}

function rememberPreview() {
  if (!activeSession) savePreferences({mode, queue, searchQuery, selected: [...selected]});
}

function writeSessions(next) {
  try {
    sessionStore.write(next);
    sessions = next;
    activeSession = sessions.find(session => session.phase === "active");
    return true;
  } catch (error) {
    notice("作業を保存できませんでした。 " + error.message);
    return false;
  }
}

function replaceSession(session) {
  return writeSessions(sessions.map(item => item.id === session.id ? session : item));
}

const visibilityControls = ["changed", "hide-skipped", "hide-excluded"];
function expandedFor(session) {
  return session.search ? showFullSearchDocuments : session.mode === "in-progress" && session.queue === "detail"
    ? showFullDetailDocuments : showAllDocuments;
}

function readingPosition(session = activeSession) {
  const position = {y: scrollY};
  if (!session) return position;
  position.filters = Object.fromEntries(visibilityControls.map(id => [id, $(id).checked]));
  position.expanded = session.docs.map(doc => doc.number).filter(n => expandedFor(session).has(n));
  const section = [...reader.children].find(node => node.getBoundingClientRect().bottom > 0);
  if (!section || section.getBoundingClientRect().top >= innerHeight) return position;
  const bottom = section.querySelector("header").getBoundingClientRect().bottom;
  const node = [...section.querySelectorAll(".sentence, .rendaku-row")].find(row =>
    row.getClientRects().length && row.getBoundingClientRect().bottom > bottom) ?? section;
  return {...position, document: section.id, anchor: node.id, offset: node.getBoundingClientRect().top};
}

function restoreReadingPosition(position) {
  let node = position.anchor && $(position.anchor);
  const section = position.document && $(position.document);
  if (!node?.getClientRects().length && section) {
    const distance = row => Math.abs(Number(row.id.slice(9)) - Number(position.anchor.slice(9)));
    node = [...section.querySelectorAll(".sentence")].filter(row => row.getClientRects().length)
      .sort((a, b) => distance(a) - distance(b))[0] ?? section;
  }
  scrollTo(0, node?.getClientRects().length ? scrollY + node.getBoundingClientRect().top - position.offset : position.y);
}

function rememberWork(position = activeSession?.position) {
  for (const [key, draft] of editors) {
    if (draft.replayBase !== undefined) continue;
    const doc = renderedDocuments.get(Number(key.split(":")[0]));
    const edit = editorReplayEdit(key, doc);
    if (edit) draft.replayBase = editReplayBase(doc, edit);
  }
  return activeSession && replaceSession({...activeSession, position, edits: [...edits], editors: [...editors]});
}

function storedEdits(session) {
  edits.clear();
  editors.clear();
  for (const [key, value] of session?.edits ?? []) edits.set(key, value);
  for (const [key, value] of session?.editors ?? []) editors.set(key, structuredClone(value));
}

function reserved(number) {
  return submissionReservation(sessions, index, number, activeSession?.id);
}

function canEdit() {
  return activeSession && !staleDocuments(activeSession, index).length;
}

function selectionDescription(docs) {
  const ranges = [];
  for (const number of docs.map(doc => doc.display_number ?? displayNumber(doc.number)).sort((a, b) => a - b)) {
    const last = ranges.at(-1);
    if (last && last[1] === number - 1) last[1] = number;
    else ranges.push([number, number]);
  }
  return ranges.map(([start, end]) => start === end ? String(start) : start + "–" + end).join("、");
}

function renderRevisionNotice() {
  const changed = activeSession && latestRevisions ? staleDocuments(activeSession, latestRevisions) : [];
  $("revision-notice").hidden = !changed.length;
  if (changed.length) {
    const text = "文書 " +
      selectionDescription(changed.map(number => ({number}))) + " が更新されました。";
    if ($("revision-notice-text").textContent !== text) $("revision-notice-text").textContent = text;
  }
  return changed.length > 0;
}

function renderWorkControls() {
  renderRevisionNotice();
  const stale = activeSession ? staleDocuments(activeSession, index) : [];
  const eligible = activeEntries().filter(doc => selected.has(doc.number) && doc.state !== "excluded");
  const overlap = !showSearch && !activeSession && eligible.some(doc => reserved(doc.number));
  const searchScope = showSearch && !activeSession ? searchPageEntries() : [];
  const busy = reader.getAttribute("aria-busy") === "true";
  $("review-phase").textContent = activeSession
    ? "作業中 · " + submissionScope(activeSession)
    : showSearch ? "検索プレビュー"
    : "プレビュー" + (eligible.length ? " · 作業対象 " + eligible.length + " 件" : "");
  reader.classList.toggle("working", Boolean(activeSession));
  $("start-work").hidden = Boolean(activeSession || showSearch || mode === "archive");
  $("start-work").disabled = Boolean(showSearch) || !sessionStore?.writable || !eligible.length || overlap
    || busy;
  const startSearch = $("start-search-work");
  startSearch.hidden = !searchScope.length;
  startSearch.textContent = "検索結果で作業開始（" + searchScope.length + "文書）";
  const searchBlocked = searchScope.some(doc => reserved(doc.number));
  startSearch.disabled = !sessionStore?.writable || busy || searchBlocked;
  startSearch.title = searchBlocked ? "このページに別の作業で確保中の文書があります。" : "このページの文書で作業開始";
  $("pause-work").hidden = $("discard-work").hidden = $("submit").hidden =
    $("bottom-work-controls").hidden = !activeSession;
  for (const id of ["query", "submit-search", "reset-search"]) $(id).disabled = Boolean(activeSession);
  const returned = activeSession?.returnOf;
  const resolved = returned && !pendingReturn(activeSession, index);
  const status = $("return-status");
  status.hidden = !returned;
  if (returned) {
    const {unapplied, returnReason, restoredCount} = activeSession;
    status.replaceChildren(element("p", resolved ? "この差し戻しはすでに処理されています。" :
      returnReason + (restoredCount ? " 前回の編集を" + restoredCount + "件復元しました。" : "")));
    if (!resolved && unapplied.length) {
      status.append(element("strong", "以下の編集は復元できませんでした。必要な変更を入力し直してください。", "warning"));
      for (const op of unapplied) {
        const row = renderedDocuments.get(op.doc)?.sentences.find(item => item.number === op.sentence);
        status.append(element("p", (op.sentence ? "文 " + op.sentence : "文書全体") + " · " + returnProposal(op, row)));
      }
    }
  }
  $("submit").disabled = $("submit-bottom").disabled = issuePreparing || !reviewLoaded || !canEdit() || resolved ||
    !activeSession.docs.length || (mode === "completed" && !edits.size);
  const warning = (activeSession ?? currentPreparedIssue())?.replayWarning;
  $("replay-notice").hidden = !warning;
  $("replay-notice").textContent = warning ? "文書が更新されています。" +
    (warning.failed ? " 適用失敗：" + warning.failed + "件" : "") : "";
  if (stale.length && !busy) notice("文書が更新されています。再読み込みして作業を引き継いでください。");
  else if (!sessionStore?.writable) notice("このタブはプレビュー専用です。作業は先に開いたタブで続けてください。");
  else if (overlap) notice("別の作業で確保中か、イシューの取り込み待ちの文書を選択から外してください。");
}

function renderSavedSessions() {
  const saved = sessions.filter(session => {
    if (session.id === activeSession?.id) return false;
    const parent = session.payload?.return_of;
    const receipt = index.submission_receipts?.[parent];
    return !(session.phase === "submitted" && receipt &&
      returnedReviewState(parent, receipt, [session]).waiting.length);
  });
  $("saved-sessions").hidden = !saved.length;
  $("session-list").replaceChildren(...saved.map(session => {
    const row = element("li", undefined, "toolbar");
    const prepared = session.phase === "prepared" || session.phase === "rejected";
    const submitted = session.phase === "submitted";
    const stale = submitted ? [] : staleDocuments(session, index);
    const history = session.payload?.format === historyIssueFormat;
    const phase = {prepared: "イシュー準備済み", submitted: "提出済み · 取り込み待ち",
                   rejected: "イシューを取り込めませんでした", active: "作業中", paused: "中断中"}[session.phase];
    const name = phase + " · " + submissionScope(session);
    const label = element("div", name, "session-label");
    if (session.receipt?.reason) label.append(element("small", session.receipt.reason));
    if (history && !submitted && staleIssue(session)) label.append(element("small", "辞書の状態が更新されました"));
    if (stale.length) label.append(element("small", "更新あり · 文書 " + stale.map(displayNumber).join("、")));
    const actions = element("div", undefined, "actions");
    if (!submitted) {
      const action = button(prepared ? "イシュー本文を表示" : "再開", () => {
        if (prepared) reopenPreparedIssue(session.id);
        else navigateSelection(() => resumeWork(session.id));
      });
      action.disabled = !sessionStore.writable;
      const discard = button("破棄", () => discardSavedWork(session));
      discard.disabled = !sessionStore.writable;
      actions.append(action, discard);
      if (session.phase === "rejected" && !staleIssue(session)) {
        const retry = button("再提出を準備", () => reopenPreparedIssue(session.id, {retry: true}));
        retry.disabled = !sessionStore.writable;
        actions.prepend(retry);
      }
    } else {
      const undo = button("未提出に戻す", () => undoSubmitted(session.id));
      undo.disabled = !sessionStore.writable;
      actions.append(undo);
    }
    row.append(label, actions);
    return row;
  }));
}

function setHistoryOpen(open) {
  const opening = open && !historyOpen;
  historyOpen = open;
  $("dictionary-history").hidden = !open;
  $("document-picker").hidden = reader.hidden = open;
  $("document-work-controls").hidden = open || mode === "archive";
  $("archive").setAttribute("aria-pressed", String(!open && mode === "archive"));
  $("dictionary-history-tab").setAttribute("aria-pressed", String(open));
  $("in-progress").setAttribute("aria-pressed", String(!open && mode === "in-progress"));
  $("completed").setAttribute("aria-pressed", String(!open && mode === "completed"));
  savePreferences({dictionaryHistoryOpen: open});
  if (open) {
    renderDictionaryHistory();
    if (opening && !jumpToUnreadDictionary()) $("dictionary-history").scrollIntoView({block: "start"});
  }
}

function currentHistoryActions(actions) {
  const entries = new Map((index.dictionary_history ?? []).map(entry => [entry.id, entry.revision]));
  return actions.filter(action => entries.get(action.id) === action.revision);
}

function staleIssue(session) {
  const actions = session.payload?.dictionary_actions;
  if (!pendingReturn(session, index)) return true;
  return actions ? currentHistoryActions(actions).length !== actions.length : staleDocuments(session, index).length > 0;
}

function renderDictionaryFindings(findings) {
  const box = element("div", undefined, "dictionary-history-findings");
  const changes = element("dl");
  for (const finding of findings ?? []) {
    const tokens = units => units.map(unit => {
      if (typeof unit === "string") return unit;
      const [surface, reading] = unit;
      return reading ? surface + "（" + reading + "）" : surface;
    }).join("｜");
    changes.append(element("dt", "文書 " + displayNumber(finding.document) + " · 文 " + finding.sentence),
      element("dd", "登録前　" + tokens(finding.before)),
      element("dd", "登録後　" + tokens(finding.after)),
      element("dd", finding.reason));
  }
  box.append(changes);
  return box;
}

function heldNoticeKey(entry) {
  return entry.disabled && entry.events.at(-1)?.action === "rejected" && dictionaryEntryVersion(entry);
}

function noticeKeys() {
  const shared = new Set(index.dictionary_notices_read ?? []);
  return [...new Set([...(index.dictionary_history ?? []).map(heldNoticeKey).filter(Boolean),
    ...(index.dictionary_declines ?? []).map(dictionaryDeclineVersion)])].filter(key => !shared.has(key));
}

function dictionaryIssueKeys(field, phases) {
  return sessions.filter(session => phases.includes(session.phase))
    .flatMap(session => session.payload?.[field] ?? []);
}

function unreadDictionaryHistory(versions, phases = ["submitted"]) {
  const read = new Set([...(index.dictionary_history_read ?? []), ...dictionaryIssueKeys("dictionary_history_read", phases)]);
  return versions.filter(key => !read.has(key));
}

function hasDictionaryAcknowledgment(keys) {
  const local = new Set(preferences.dictionaryNoticesRead ?? []);
  const pending = new Set(dictionaryIssueKeys("dictionary_notices_read", ["prepared", "submitted"]));
  return keys.some(key => local.has(key) && !pending.has(key));
}

function unreadDictionaryNotices() {
  const local = new Set([...(preferences.dictionaryNoticesRead ?? []),
    ...dictionaryIssueKeys("dictionary_notices_read", ["submitted"])]);
  return new Set(noticeKeys().filter(key => !local.has(key)));
}

function renderDictionaryHistoryTab() {
  const count = unreadDictionaryNotices().size;
  const badge = $("dictionary-history-badge");
  badge.hidden = !count;
  badge.textContent = String(count);
  badge.setAttribute("aria-label", "辞書登録の未確認通知 " + count + "件");
}

function dismissDictionaryNotice(key, focus) {
  savePreferences({dictionaryNoticesRead: [...(preferences.dictionaryNoticesRead ?? []), key]});
  renderDictionaryHistory(focus);
}

function jumpToUnreadDictionary() {
  const first = $("dictionary-history-entries").querySelector("[data-unread]");
  if (!first) return false;
  const toolbar = $("dictionary-history-toolbar");
  window.scrollTo({top: scrollY + first.getBoundingClientRect().top - toolbar.offsetHeight - 8, behavior: "instant"});
  return true;
}

function renderDictionaryHistory(focus) {
  const entries = index.dictionary_history ?? [];
  const queued = index.dictionary_pending ?? [];
  const declines = index.dictionary_declines ?? [];
  const unread = unreadDictionaryNotices();
  const versions = dictionaryHistoryVersions(index);
  const unreadHistory = new Set(unreadDictionaryHistory(versions));
  const list = $("dictionary-history-entries");
  const previousScroll = scrollY;
  const headerEnd = $("dictionary-history-toolbar").getBoundingClientRect().bottom;
  const anchor = [...list.children].find(item => {
    const rect = item.getBoundingClientRect();
    return rect.bottom > Math.max(headerEnd, 0) && rect.top < innerHeight;
  });
  const anchorTop = anchor?.getBoundingClientRect().top;
  const openItems = new Set([...list.querySelectorAll("details[open]")]
    .map(details => details.closest("li").dataset.historyItem));
  const rendered = new Map();
  function recordRow(row, version, identity = version) {
    row.dataset.historyItem = identity;
    if (unreadHistory.has(version)) {
      row.dataset.unread = "";
      (row.querySelector(".dictionary-history-head") ?? row).prepend(element("span", "未読", "dictionary-unread"));
    }
    if (openItems.has(identity)) {
      const details = row.querySelector("details");
      if (details) details.open = true;
    }
    rendered.set(version, row);
  }
  renderDictionaryHistoryTab();
  const drafts = new Map(currentHistoryActions(preferences.dictionaryDraft ?? []).map(action => [action.id, action]));
  const prepared = sessions.filter(session => session.phase === "prepared" || session.phase === "submitted")
    .flatMap(session => session.payload?.dictionary_actions ?? []);
  const pending = new Map(currentHistoryActions([...prepared, ...(preferences.dictionaryAwaiting ?? [])])
    .map(action => [action.id, action]));
  $("dictionary-history-status").textContent = [
    drafts.size ? drafts.size + " 件の変更を準備中" : "",
    queued.length ? "登録待ち " + queued.length + " 件" : "",
    entries.length || declines.length ? entries.length + declines.length + " 件の履歴" : "",
    unreadHistory.size ? "未読 " + unreadHistory.size + " 件" : "",
  ].filter(Boolean).join(" · ") || "登録履歴はありません。";
  $("dictionary-issue").disabled = !sessionStore.writable || historyPreparing ||
    (!drafts.size && !hasDictionaryAcknowledgment(noticeKeys()) &&
      !unreadDictionaryHistory(versions, ["prepared", "submitted"]).length);
  $("dictionary-unread-jump").disabled = !unreadHistory.size;
  const labels = {registered: "登録", disabled: "無効化", enabled: "再有効化", rejected: "Sudachi比較で登録保留"};
  const issueLink = issue => {
    const link = element("a", "イシュー #" + issue);
    link.href = index.issue_url.replace(/\/new$/, "/" + issue);
    link.target = "_blank";
    link.rel = "noopener noreferrer";
    return link;
  };
  for (const item of queued) {
    const row = element("li", "登録待ち");
    if (item.issue && index.issue_url) row.append(" · ", issueLink(item.issue));
    recordRow(row, dictionaryPendingVersion(item));
  }
  for (const item of declines) {
    const row = element("li");
    const key = dictionaryDeclineVersion(item);
    const showNotice = unread.has(key);
    if (showNotice) row.append(element("span", "！ ", "dictionary-history-alert"));
    row.append(element("strong", item.surface + "（" + item.reading + "）"),
      " · 登録却下", element("p", item.reason));
    if (item.issue && index.issue_url) row.append(issueLink(item.issue), " ");
    if (showNotice) {
      const dismiss = button("OK", () => dismissDictionaryNotice(key), "通知を閉じる");
      dismiss.disabled = !sessionStore.writable;
      row.append(dismiss);
    }
    recordRow(row, key);
  }
  for (const entry of entries) {
    const item = element("li");
    const head = element("div", undefined, "dictionary-history-head");
    const pendingAction = pending.get(entry.id);
    const requested = drafts.get(entry.id) ?? pendingAction;
    const disabled = requested?.disabled ?? entry.disabled;
    const latest = entry.events.at(-1);
    const held = entry.disabled && latest?.action === "rejected";
    const acknowledgement = heldNoticeKey(entry);
    const showNotice = unread.has(acknowledgement);
    const label = disabled ? (held ? "再登録" : "再有効化") : "今後の解析で無効化";
    const toggle = button("⊘", () => {
      if (historyPreparing) return;
      if (drafts.has(entry.id)) drafts.delete(entry.id);
      else drafts.set(entry.id, {id: entry.id, revision: entry.revision, disabled: !entry.disabled});
      savePreferences({dictionaryDraft: [...drafts.values()]});
      renderDictionaryHistory(entry.id);
    }, label);
    toggle.className = "scope-toggle";
    toggle.dataset.entry = entry.id;
    toggle.setAttribute("aria-label", entry.surface + " · " + label);
    toggle.setAttribute("aria-pressed", String(disabled));
    toggle.disabled = !sessionStore.writable || historyPreparing || Boolean(pendingAction);
    const pos = entry.pos.filter(part => part !== "*").join("・");
    const status = requested ? (requested.disabled ? "無効化" : held ? "再登録" : "再有効化") +
      (pendingAction ? " · 適用待ち" : " · 未提出") : held ? "登録保留" : entry.disabled ? "無効" : "有効";
    head.append(toggle);
    if (showNotice) {
      const marker = element("span", "！", "dictionary-history-alert");
      marker.title = "Sudachi比較で保留された項目";
      head.append(marker);
    }
    head.append(element("strong", entry.surface, "dictionary-history-word"),
      element("span", entry.reading), element("span", pos, "dictionary-history-meta"),
      element("span", status, "dictionary-history-meta"));
    item.append(head);
    const info = element("details", undefined, "dictionary-info");
    const summary = element("summary", "ⓘ");
    summary.setAttribute("aria-label", entry.surface + "の登録経緯");
    const events = element("ul", undefined, "dictionary-history-events");
    if (!["registered", "rejected"].includes(entry.events[0]?.action)) {
      events.append(element("li", "既存の辞書項目 · 登録時の記録なし"));
    }
    if (entry.forms > 1) events.append(element("li", "活用形を含む " + entry.forms + " 形"));
    for (const event of entry.events) {
      const line = element("li", labels[event.action] + " · " + new Date(event.date).toLocaleDateString("ja-JP"));
      if (event.issue && index.issue_url) {
        line.append(" · ", issueLink(event.issue));
      }
      if (event.sources?.length) {
        const sources = element("ul");
        for (const source of event.sources) {
          sources.append(element("li", "文書 " + displayNumber(source.document) + " · 文 " + source.sentence +
            (source.reason ? " · " + source.reason : "")));
        }
        line.append(sources);
      }
      if (event.findings?.length) line.append(renderDictionaryFindings(event.findings));
      events.append(line);
    }
    info.append(summary, events);
    item.append(info);
    if (showNotice) {
      const notice = renderDictionaryFindings(latest.findings);
      notice.prepend(element("strong", "Sudachi比較で登録を保留しました"));
      const dismiss = button("OK", () => dismissDictionaryNotice(acknowledgement, entry.id), "通知を閉じる");
      dismiss.disabled = !sessionStore.writable;
      notice.classList.add("dictionary-history-notice");
      notice.append(dismiss);
      item.append(notice);
    }
    recordRow(item, dictionaryEntryVersion(entry), entry.id);
  }
  list.replaceChildren(...versions.map(version => rendered.get(version)));
  if (anchor) {
    const current = list.querySelector('[data-history-item="' + CSS.escape(anchor.dataset.historyItem) + '"]');
    window.scrollBy({top: current ? current.getBoundingClientRect().top - anchorTop : previousScroll - scrollY,
      behavior: "instant"});
  }
  if (focus) list.querySelector('[data-entry="' + CSS.escape(focus) + '"]')?.focus({preventScroll: true});
}

async function prepareDictionaryIssue() {
  const draft = currentHistoryActions(preferences.dictionaryDraft ?? []);
  const keys = noticeKeys();
  const versions = dictionaryHistoryVersions(index);
  const history = unreadDictionaryHistory(versions);
  const acknowledge = draft.length || hasDictionaryAcknowledgment(keys);
  if (!sessionStore.writable || historyPreparing ||
      (!acknowledge && !unreadDictionaryHistory(versions, ["prepared", "submitted"]).length)) return;
  historyPreparing = true;
  renderDictionaryHistory();
  try {
    index = await fetchIndex();
    const dictionaryActions = currentHistoryActions(draft);
    if (dictionaryActions.length !== draft.length) throw new Error("辞書の状態が更新されました。変更を確認してください。");
    const payload = {format: historyIssueFormat, submission: crypto.randomUUID(), dictionary_actions: dictionaryActions};
    if (acknowledge && keys.length) payload.dictionary_notices_read = keys;
    if (history.length) payload.dictionary_history_read = history;
    const session = {id: crypto.randomUUID(), phase: "prepared", docs: [], payload, privateNotes: {}};
    if (!writeSessions([...sessions, session])) throw new Error("イシューの下書きを保存できませんでした。");
    savePreferences({dictionaryDraft: []});
    historyPreparing = false;
    renderDictionaryHistory();
    renderSavedSessions();
    showPreparedIssue(session, true);
  } catch (error) {
    historyPreparing = false;
    renderDictionaryHistory();
    $("dictionary-history-status").textContent = error.message;
  }
}

function settings() {
  const values = {};
  for (const id of controls) {
    const node = $(id);
    values[id] = node.type === "checkbox" ? node.checked : node.value;
  }
  try { localStorage.setItem(escapedKey + "-display", JSON.stringify(values)); } catch {}
  reader.dataset.font = values.font;
  reader.style.setProperty("--body-size", values.size + "px");
  reader.style.setProperty("--nonkana", values.scale);
  reader.classList.toggle("spaces", values.spaces);
  reader.classList.toggle("highlight", values.highlight);
  const filtering = values.changed || values["hide-skipped"] || values["hide-excluded"];
  reader.classList.toggle("has-visibility-filters", filtering);
  reader.classList.toggle("hide-unchanged", values.changed);
  reader.classList.toggle("hide-skipped", values["hide-skipped"]);
  reader.classList.toggle("hide-excluded", values["hide-excluded"]);
  if (!filtering) {
    showAllDocuments.clear();
    for (const section of reader.querySelectorAll(".document.show-all")) {
      section.classList.remove("show-all");
      section.querySelector(".document-view-toggle").textContent = "全部表示";
    }
  }
}

function renderIndex() {
  const searchWork = Boolean(activeSession?.search);
  const entries = pickerEntries(), paged = Boolean(showSearch && !searchWork);
  const scrollable = mode === "completed" && !showSearch && !searchWork;
  const pages = Math.max(1, Math.ceil(entries.length / perPage));
  const currentPage = Math.min(searchPage, pages - 1);
  if (paged) searchPage = currentPage;
  const visible = paged ? entries.slice(currentPage * perPage, (currentPage + 1) * perPage) : entries;
  const numbers = $("numbers");
  const currentQueue = mode === "in-progress" ? queue : "";
  const queueScrollTop = currentQueue && numbers.dataset.renderedQueue === currentQueue ? numbers.scrollTop : 0;
  numbers.dataset.renderedQueue = currentQueue;
  numbers.classList.toggle("completed-numbers", mode === "completed");
  numbers.classList.toggle("scrollable-numbers", scrollable);
  numbers.replaceChildren(...visible.map(doc => {
    const labelNumber = doc.display_number ?? doc.number;
    if (mode === "archive") {
      const label = doc.state === "excluded" ? "除外" : "スキップ";
      const node = button(String(labelNumber), () => $("document-" + doc.number)?.scrollIntoView(),
        "文書 " + labelNumber + " · " + label);
      node.classList.add(doc.state === "excluded" ? "excluded-number" : "skipped-number");
      return node;
    }
    if (showSearch || searchWork) {
      const node = button(String(labelNumber), () => $("document-" + doc.number)?.scrollIntoView(),
        "文書 " + labelNumber + " の検索結果へ移動");
      node.setAttribute("aria-controls", "document-" + doc.number);
      return node;
    }
    const node = button(String(labelNumber), () => {
      const remove = selected.has(doc.number);
      navigateSelection(() => {
        if (remove) selected.delete(doc.number);
        else selected.add(doc.number);
        draw();
      });
    }, "文書 " + labelNumber + " · " + (doc.state === "excluded" ?
      (doc.pre_screened ? "事前スクリーニングで除外" : "除外済み") : doc.count + " 文"));
    if (doc.state === "excluded") node.classList.add("excluded-number");
    const reservation = reserved(doc.number);
    if (reservation) {
      if (reservation.phase === "submitted" && !selected.has(doc.number)) node.disabled = true;
      node.classList.add("reserved-number");
      const label = reservation.phase === "submitted" ? "提出済み · 取り込み待ち" :
        reservation.phase === "prepared" ? "イシュー準備済み" :
        reservation.phase === "active" ? "作業中" : "中断中の作業";
      node.setAttribute("aria-label", labelNumber + " · " + label);
      node.title += " · " + label;
    }
    node.setAttribute("aria-pressed", selected.has(doc.number));
    return node;
  }));
  numbers.scrollTop = scrollable ? completedScrollTop : queueScrollTop;
  $("pagination").hidden = !paged || pages < 2;
  $("page-number").textContent = (currentPage + 1) + " / " + pages;
  $("prev-page").disabled = currentPage === 0;
  $("next-page").disabled = currentPage >= pages - 1;
  $("selection-actions").hidden = Boolean(showSearch || searchWork || mode === "archive");
  if (!$("selection-actions").hidden) {
    const first = selectableEntries(entries)[0];
    if (!selectionStartEdited) $("selection-start").value = first ? first.display_number ?? first.number : "";
    $("select-from-button").disabled = !first;
  }
  const selection = entries.filter(doc => selected.has(doc.number));
  $("selection-count").textContent = showSearch && !searchWork ? entries.length + " 件の文書が一致" :
    selection.length + " 件選択" + (selection.length ? "（文書 " + selectionDescription(selection) + "）" : "");
  $("bulk-count").textContent = index.documents.filter(doc => doc.state === "bulk" && !doc.skipped).length;
  $("detail-count").textContent = index.documents.filter(doc => doc.state === "detail" && !doc.skipped).length;
  $("archive-count").textContent = index.documents.filter(doc => doc.skipped || doc.state === "excluded").length;
  if (mode === "archive") {
    const excluded = entries.filter(doc => doc.state === "excluded").length;
    $("selection-count").textContent = "スキップ " + (entries.length - excluded) + " 件 · 除外 " + excluded + " 件";
  }
  return visible;
}

function storeEdit(key, change) {
  if (change) edits.set(key, {...change, replayBase: editReplayBase(renderedDocuments.get(change.doc), change)});
  else edits.delete(key);
}

function record(key, change) {
  if (!canEdit()) return;
  storeEdit(key, change);
  rememberWork();
  renderWorkControls();
}

function dictionaryKey(entry) {
  return JSON.stringify([entry.lemma, entry.reading]);
}

function dictionaryProposal(entry) {
  const key = candidateKey(entry);
  const decision = activeSession?.dictionaryDecisions?.[key] ?? selectedDictionaryVotes.get(key);
  return decision ? decision.proposal : entry.decision?.proposal;
}

function registrationForm(entry) {
  const proposal = entry.kind === "candidate" ? dictionaryProposal(entry) : entry;
  return {lemma: proposal?.lemma ?? entry.surface, reading: proposal?.reading ?? entry.reading};
}

function alreadyRegistered(entry, pairs = activeDictionaryPairs) {
  const {lemma, reading} = registrationForm(entry);
  return pairs.has(registrationKey(lemma, reading));
}

function dictionaryBadge(entry, text, editing) {
  if (entry.kind !== "proposed" || !editing || mode !== "in-progress") return element("span", text);
  const key = dictionaryKey(entry);
  const badge = button(text, () => {
    if (!canEdit()) return;
    const disabled = new Set(activeSession.dictionaryDisabled);
    if (!disabled.delete(key)) disabled.add(key);
    if (!replaceSession({...activeSession, dictionaryDisabled: [...disabled]})) return;
    for (const copy of reader.querySelectorAll(".dictionary-toggle")) {
      if (copy.dataset.dictionaryKey === key) copy.setAttribute("aria-pressed", String(!disabled.has(key)));
    }
  }, "辞書への登録を切り替え");
  badge.className = "dictionary-toggle";
  badge.dataset.dictionaryKey = key;
  badge.setAttribute("aria-pressed", String(!activeSession.dictionaryDisabled?.includes(key)));
  return badge;
}

function votedDictionaryBadge(entry, editing) {
  const key = candidateKey(entry);
  const vote = selectedDictionaryVotes.get(key);
  const decision = activeSession?.dictionaryDecisions?.[key] ?? vote;
  const defaultEnabled = decision?.enabled ?? false;
  const enabled = activeSession?.dictionaryOverrides?.[key] ?? defaultEnabled;
  const proposal = dictionaryProposal(entry);
  const surface = proposal?.lemma ?? entry.surface;
  const reading = proposal?.reading ?? entry.reading;
  const addition = entry.reading_addition;
  const alternate = addition && activeSession?.reclassify?.includes(key);
  const text = (alternate ? "別品詞で登録" : addition ? "読み追加" : "辞書候補") + " · " + surface + "（" + hiragana(reading) + "）";
  const toggle = editing && mode === "in-progress" && vote && proposal;
  const badge = toggle ? button(text, () => {
    if (!canEdit()) return;
    const overrides = {...activeSession.dictionaryOverrides};
    const next = !(overrides[key] ?? defaultEnabled);
    overrides[key] = next;
    if (!replaceSession({...activeSession, dictionaryOverrides: overrides})) return;
    for (const copy of reader.querySelectorAll(".dictionary-vote-toggle")) {
      if (copy.dataset.dictionaryKey === key) copy.setAttribute("aria-pressed", String(next));
    }
  }, "辞書への登録を切り替え") : element("span", text, "dictionary-vote-label");
  if (toggle) {
    badge.className = "dictionary-toggle dictionary-vote-toggle";
    badge.dataset.dictionaryKey = key;
    badge.setAttribute("aria-pressed", String(enabled));
  } else {
    badge.classList.toggle("cancelled", !enabled);
  }

  const info = element("details", undefined, "dictionary-info");
  const summary = element("summary", "ⓘ");
  summary.setAttribute("aria-label", surface + (addition ? "の読みと辞書情報" : "の文書別判断"));
  info.append(summary);
  if (addition) {
    info.append(element("p", addition.source ? "原文の読み · " + addition.source :
      "付与された読み · " + hiragana(entry.reading)));
    const existing = addition.existing.map(({reading, pos}) =>
      reading + "（" + pos.filter(part => part !== "*").join("・") + "）");
    info.append(element("p", "既存の辞書項目 · " + (existing.join("、") || "なし")));
    if (toggle) {
      info.append(element("p", "別品詞を選ぶと、提出後に品詞・原形を調べ、詳細処理で登録を確認します。"));
      info.append(button(alternate ? "読み追加に戻す" : "別品詞で登録", () => {
        if (!canEdit()) return;
        const keys = new Set(activeSession.reclassify);
        if (alternate) keys.delete(key); else keys.add(key);
        if (replaceSession({...activeSession, reclassify: [...keys],
          dictionaryOverrides: {...activeSession.dictionaryOverrides, [key]: true}})) draw();
      }));
    }
  }
  if (surface !== entry.surface || reading !== entry.reading) {
    info.append(element("p", "文中の表記 · " + entry.surface + "（" + hiragana(entry.reading) + "）"));
  }
  if (!proposal) info.append(element("p", "登録できる品詞・原形を特定できないため、有効にできません。"));
  const reasons = element("ul");
  for (const [number, decisions] of vote?.documents ?? []) {
    const line = element("li");
    line.append(element("strong", "文書 " + displayNumber(number)));
    for (const decision of decisions.values()) {
      const form = decision.proposal;
      const status = form ? (decision.register === false ? "見送り · " : "") +
        form.pos.filter(item => item !== "*").join("・") + " · 原形 " + form.lemma + "（" + hiragana(form.reading) + "）" :
        decision.label ? "品詞要確認（" + decision.label + "）" : "見送り（品詞・原形未確定）";
      line.append(element("p", status + " · " + [...decision.reasons].join(" / ")));
    }
    reasons.append(line);
  }
  info.append(reasons);
  return [badge, info];
}

function dictionaryNotes(entries, text, editing, splitSelected) {
  let boxes;
  function registered(entry) {
    const base = !entry.lemma && headwords.get(candidateKey(entry));
    const term = entry.lemma || base?.surface || entry.surface;
    let reading = base?.reading ?? entry.reading;
    if (entry.span && term === entry.surface) {
      boxes ??= [...text.querySelectorAll(".unit")].filter(box => box.reviewUnit);
      const [start, end] = entry.span;
      const unit = boxes.find(box => box.reviewUnit.start === start && box.reviewUnit.end === end &&
        box.reviewUnit.surface === entry.surface);
      const current = unit?.displayedReading;
      if (current && current !== reading) reading = hiragana(reading) + " → " + hiragana(current);
    }
    registrations.set(JSON.stringify([term, reading]), {term, reading});
  }
  const candidates = new Map(), registrations = new Map(), matches = new Map(), queued = new Map();
  for (const entry of entries ?? []) {
    if (entry.pending_registration) {
      queued.set(dictionaryKey(entry), entry);
    } else if (entry.kind === "candidate" || entry.kind === "proposed") {
      if (alreadyRegistered(entry)) {
        const form = registrationForm(entry);
        registered({...entry, ...form});
        continue;
      }
      const key = entry.kind === "candidate" ? candidateKey(entry) : dictionaryKey(entry);
      const previous = candidates.get(key);
      if (!previous || (entry.kind === "candidate" && previous.kind === "proposed") ||
          (entry.kind === previous.kind && splitSelected(previous) && !splitSelected(entry))) {
        candidates.set(key, entry);
      }
    } else if (entry.kind === "registered" && (entry.review_registered || entry.lemma ||
        index.dictionary_history?.some(item =>
          item.surface === entry.surface && item.reading === entry.reading &&
          item.events?.some(event => event.action === "registered" || event.action === "rejected")))) {
      registered(entry);
    } else if (entry.kind === "boundary_match") {
      matches.set(JSON.stringify([entry.surface, entry.reading]), entry);
    }
  }
  if (!candidates.size && !registrations.size && !matches.size && !queued.size) return null;

  const notes = element("ul", undefined, "dictionary-notes");
  for (const entry of queued.values()) notes.append(element("li", "登録待ち · " + entry.surface));
  for (const entry of candidates.values()) {
    const item = element("li", undefined, "dictionary-candidate");
    if (splitSelected(entry) === "withdraw") {
      item.append(element("span", "辞書候補 · " + entry.surface + "（" + hiragana(entry.reading) + "）",
        "dictionary-vote-label cancelled"), element("span", "（分割を選択）"));
    } else if (entry.kind === "candidate") {
      item.append(...votedDictionaryBadge(entry, editing));
      if (splitSelected(entry) === "internal") item.append(element("span", "（内部分割あり）"));
    } else {
      item.classList.add("dictionary-proposed");
      const term = entry.lemma && entry.lemma !== entry.surface ? entry.surface + " → " + entry.lemma : entry.surface;
      item.append(dictionaryBadge(entry, "辞書候補 · " + term + "（" + entry.reading + "）", editing));
    }
    notes.append(item);
  }
  for (const {term, reading} of registrations.values()) {
    notes.append(element("li", "辞書登録済み · " + term + "（" + reading + "）", "dictionary-registered"));
  }
  for (const entry of matches.values()) {
    notes.append(element("li", "区切り修正で辞書に一致 · " + entry.surface + "（" + entry.reading + "）",
      "dictionary-boundary-match"));
  }
  return notes;
}

function orderedReadingChoices(unit) {
  const choices = unit.choices.map(choice => choice.reading);
  const start = choices.indexOf(unit.reading);
  if (start > 0) choices.push(...choices.splice(0, start));
  const history = index.reading_frequencies?.[unit.surface];
  if (!history || choices.length < 3) return choices;
  const [first, ...alternatives] = choices;
  let pending = alternatives.filter(reading => reading !== null)
    .sort((a, b) => (history[b] ?? 0) - (history[a] ?? 0));
  const ordered = [first];
  while (pending.length) {
    const head = ordered.at(-1);
    const group = head && voiceGroups.find(group => group.includes(head[0]));
    if (group) {
      const siblings = reading => group.includes(reading[0]) && reading.slice(1) === head.slice(1);
      ordered.push(...alternatives.filter(reading => reading && pending.includes(reading) && siblings(reading)));
      pending = pending.filter(reading => !siblings(reading));
    }
    if (pending.length) ordered.push(pending.shift());
  }
  if (alternatives.includes(null)) ordered.push(null);
  return ordered;
}

function readingChoiceKeys(doc, sentence, unit) {
  const base = doc.number + ":" + sentence.number + ":" + unit.start;
  const key = base + (unit.layout ? ":" + JSON.stringify(unit.layout) : "");
  return [key, unit.layout?.choice === null ? base : key];
}

// Keep the readings and detail marks for each provisional partition.
function copyProvisionalReading(edit, member) {
  const offset = member.span[0] - edit.layout.provisional;
  const layout = {...edit.layout, provisional: member.span[0]};
  const span = edit.span.map(point => point + offset);
  const key = edit.op.startsWith("mark_") ? reviewMarkKey(edit.doc, member.sentence, span[0], edit.op, layout) :
    edit.doc + ":" + member.sentence + ":" + span[0] + ":" + JSON.stringify(layout);
  return [key, {...edit, sentence: member.sentence, span, layout}];
}

function provisionalReadings(doc, member) {
  return [...edits].filter(([, edit]) => edit.doc === doc.number && edit.sentence === member.sentence &&
    edit.layout?.provisional === member.span[0] && (edit.op === "reading" || isReviewRangeEdit(edit.op)));
}

function saveUnitEdit(key, edit, reset, linked) {
  if (!linked) return record(key, reset ? null : edit);
  for (const member of linked) {
    const [peerKey, peerEdit] = copyProvisionalReading(edit, member);
    storeEdit(peerKey, reset ? null : peerEdit);
  }
  rememberWork();
}

function readingChoice(doc, sentence, unit, indexAt, linked = null) {
  const [key, priorKey] = readingChoiceKeys(doc, sentence, unit);
  const existing = edits.get(key) ?? edits.get(priorKey);
  const cleared = existing?.op === "clear";
  const displayed = cleared ? null : existing ? existing.reading : unit.reading;
  const choices = orderedReadingChoices(unit);
  const optional = choices.includes(null);
  function change(reading, clear = false, focus) {
    if (priorKey !== key) edits.delete(priorKey);
    const reset = !clear && reading === unit.reading && (reading !== null || !unit.review.length);
    const edit = {op: clear ? "clear" : "reading", doc: doc.number, sentence: sentence.number,
      span: [unit.start, unit.end], prior: unit.reading, reading,
      ...(unit.layout ? {layout: unit.layout} : {})};
    saveUnitEdit(key, edit, reset, linked);
    draw(focus ?? key + ":" + indexAt);
  }
  return {key, displayed, choices, cleared, clear: () => change(null, true), next: (variants, focus) => {
    if (variants) {
      const next = variants[cleared ? 0 : variants.indexOf(displayed) + 1];
      return change(next ?? null, !next, focus);
    }
    if (optional) {
      const current = cleared ? -1 : choices.indexOf(displayed);
      change(choices[(current + 1) % choices.length]);
    } else if (choices.length) {
      const next = choices[choices.indexOf(displayed) + 1];
      if (next === undefined) change(null, true);
      else change(next);
    } else if (cleared) {
      if (priorKey !== key) edits.delete(priorKey);
      record(key, null);
      draw(key + ":" + indexAt);
    } else change(null, true);
  }};
}

function bindReviewMark(box, doc, sentence, unit, action, linked) {
  const key = reviewMarkKey(doc.number, sentence.number, unit.start, action, unit.layout);
  const marked = edits.has(key);
  bindMarkButton(box, key, marked, unit.surface + "を詳細処理に送る", () => {
    saveUnitEdit(key, {
      op: action, doc: doc.number, sentence: sentence.number,
      span: [unit.start, unit.end], prior: unit.reading, ...(unit.layout ? {layout: unit.layout} : {})
    }, marked, linked);
    draw(key);
  });
}

function bindMarkButton(box, key, marked, label, change) {
  box.classList.add("review-mark-control");
  box.classList.toggle("cleared", marked);
  box.setAttribute("role", "button");
  box.setAttribute("aria-pressed", String(marked));
  box.setAttribute("aria-label", label);
  box.dataset.focus = key;
  box.tabIndex = 0;
  const toggle = event => {
    if (!event.target.closest("button, a") && canEdit()) change();
  };
  box.addEventListener("click", toggle);
  box.addEventListener("keydown", event => {
    if (event.target !== box || !["Enter", " "].includes(event.key)) return;
    event.preventDefault();
    toggle(event);
  });
}

function bindRuby(node, control) {
  let timeout, long = false;
  function stop() { clearTimeout(timeout); }
  node.addEventListener("pointerdown", event => {
    if (event.button !== 0 || event.target.closest(".boundary-join-toggle, .hiragana-marker, .dictionary-reading-toggle")) return;
    long = false;
    if (control.clear) timeout = setTimeout(() => { long = true; control.clear(); }, 520);
  });
  for (const event of ["pointerup", "pointercancel", "pointerleave"]) node.addEventListener(event, stop);
  node.addEventListener("click", event => {
    if (!long && !event.target.closest(".boundary-join-toggle, .hiragana-marker, .dictionary-reading-toggle")) control.next();
  });
  node.addEventListener("keydown", event => {
    if (event.target.closest(".boundary-join-toggle, .hiragana-marker, .dictionary-reading-toggle")) return;
    const clearing = ["Delete", "Backspace"].includes(event.key);
    if (["Enter", " "].includes(event.key) || (clearing && control.clear)) {
      event.preventDefault();
      if (clearing) control.clear();
      else control.next();
    }
  });
}

function renderUnit(doc, sentence, unit, editing, footnotes, markers = [],
                    chooseReading = i => readingChoice(doc, sentence, unit, i), linked = null) {
  const box = element("span", undefined, "unit");
  box.reviewUnit = unit;
  const chars = [...unit.surface];
  function appendSurface(container, start, end) {
    let cursor = start;
    for (const {cut, node} of markers) {
      if (cut < start || cut >= end) continue;
      container.append(renderSourceText(chars.slice(cursor, cut).join(""), unit.start + cursor, sentence), node);
      cursor = cut;
    }
    container.append(renderSourceText(chars.slice(cursor, end).join(""), unit.start + cursor, sentence));
  }
  const alwaysHighlight = alwaysHighlightReading(unit, sentence.units);
  if (unit.changes.length || alwaysHighlight) {
    box.classList.add("stage-change");
    const reasons = [...unit.changes];
    if (alwaysHighlight) reasons.push("Reading marked for review");
    box.title = reasons.join(" / ") + " · " + unit.start + "–" + unit.end;
  }
  if (unit.review.length) box.classList.add("reading-review");
  if (unit.review.includes("human_rendaku_conflict")) {
    const message = unit.kanji_counter_review_key ? "漢数字の語尾と助数詞の読みについて、過去の判断が分かれています。" :
      "同じ区切り・表記で確認済みの連濁の判断が分かれています。";
    box.title = [box.title, message]
      .filter(Boolean).join(" · ");
  }
  const missingReading = missingRequiredRuby(unit);
  if (missingReading) box.title = [box.title, "要確認（読み未取得）"].filter(Boolean).join(" · ");
  if (!unit.target) {
    appendSurface(box, 0, chars.length);
    const mark = reviewMarkOperation(unit);
    if (editing && mark && (doc.state === "bulk" || doc.state === "completed" && mark === "mark_symbol")) {
      bindReviewMark(box, doc, sentence, unit, mark, linked);
    }
    return box;
  }
  const control = editing ? chooseReading(0) : {
    displayed: unit.reading, choices: unit.choices.map(choice => choice.reading),
  };
  box.readingControl = control;
  box.displayedReading = control.displayed;
  box.readingCleared = control.cleared;
  box.classList.toggle("missing-ruby", missingReading && !control.displayed && !control.cleared);
  const omitted = control.displayed === null && !control.cleared && control.choices.includes(null) &&
    (!missingReading || (editing && edits.get(control.key)?.op === "reading"));
  if (omitted && !editing) {
    appendSurface(box, 0, chars.length);
    return box;
  }
  const current = unit.choices.find(choice => choice.reading === control.displayed);
  const bases = current?.ruby?.length ? current.ruby : control.displayed === unit.reading ? unit.ruby : [];
  const pieces = bases.length ? bases : [[0, chars.length, control.displayed]];
  const assigned = control.displayed && control.displayed === unit.reading;
  const mismatch = assigned && (dictionaryMismatch(unit, activeDictionaryPairs) || unit.inflection_mismatch);
  const firstReading = assigned && firstReadingCue(doc, sentence, unit);
  const omission = assigned && readingOmissionCue(doc, sentence, unit);
  const readingCue = mismatch || firstReading || omission;
  const pair = unit.start > 0 && !unit.rendaku_separate && control.choices.some(kana => kana && kana !== control.displayed && control.displayed &&
    kana.slice(1) === control.displayed.slice(1) &&
    voiceGroups.some(group => group.includes(kana[0]) && group.includes(control.displayed[0])));
  let end = 0;
  for (const [i, [start, stop, reading]] of pieces.entries()) {
    appendSurface(box, end, start);
    const ruby = element("ruby", undefined, editing ? "ruby-control" : undefined);
    const base = readingCue && i === 0 ? element("span") : ruby;
    appendSurface(base, start, stop);
    if (base !== ruby) ruby.append(base);
    const rt = element("rt");
    if (reading && pair && start === 0) rt.append(element("span", hiragana(reading[0]), "voicing"), hiragana(reading.slice(1)));
    else rt.textContent = reading ? hiragana(reading) : omitted ? "∅" : "―";
    if (readingCue && i === 0) {
      const reasons = [];
      if (mismatch) {
        const reason = unit.inflection_mismatch ? "辞書の活用形と合わない読み（候補：" : "辞書にない読み（辞書：";
        reasons.push(reason + mismatch.map(hiragana).join("、") + "）");
      }
      if (omission) reasons.push("1文字抜けの可能性" +
        (mismatch && omission.every(word => mismatch.includes(word)) ? "" : "（候補：" + omission.map(hiragana).join("、") + "）"));
      if (firstReading) {
        const [occurrences, documents] = firstReading;
        reasons.push(`この読みは初出（確認済み${documents}文書・${occurrences}件にはなし）`);
      }
      const explanation = unit.surface + "（" + hiragana(unit.reading) + "）：" + reasons.join("。") + "。";
      footnotes.push({anchor: box, span: [unit.start, unit.end], repeatReading: unit.reading, note_ja: explanation});
      const note = element("span", explanation, "dictionary-reading-note");
      note.id = "dictionary-reading-" + doc.number + "-" + sentence.number + "-" + unit.start;
      note.hidden = true;
      const toggle = button(undefined, () => {
        note.hidden = !note.hidden;
        toggle.setAttribute("aria-expanded", String(!note.hidden));
      }, unit.surface + "の読みの確認理由を表示");
      toggle.className = "dictionary-reading-toggle";
      if (omission) toggle.classList.add("reading-omission-warning");
      toggle.setAttribute("aria-label", toggle.title);
      toggle.setAttribute("aria-expanded", "false");
      toggle.setAttribute("aria-controls", note.id);
      toggle.append(...rt.childNodes);
      rt.append(toggle);
      box.append(note);
    }
    ruby.append(rt);
    if (!editing) {
      box.append(ruby);
      end = stop;
      continue;
    }
    const trigger = base !== ruby ? base : markers.some(marker => start <= marker.cut && marker.cut < stop) ? rt : ruby;
    trigger.setAttribute("role", "button");
    trigger.tabIndex = 0;
    trigger.dataset.focus = control.key + ":" + i;
    const position = 1 + control.choices.indexOf(control.displayed);
    const description = chars.slice(start, stop).join("") + "・" +
      (control.displayed ? hiragana(control.displayed) + " " + position + "/" + control.choices.length :
        control.cleared ? "詳細処理に送る" : omitted ? "読みなし" : "読み未取得");
    const digitHint = omitted && digitRun(unit.surface) && control.choices.find(Boolean);
    trigger.title = [description, digitHint && "候補 " + hiragana(digitHint), box.title, control.scope,
      control.clear ? "クリックで変更、長押しで消去" : "クリックで読みを切り替え"].filter(Boolean).join(" · ");
    trigger.setAttribute("aria-label", trigger.title);
    if (control.cleared || control.edited || edits.has(control.key)) ruby.classList.add(control.cleared ? "cleared" : "edited");
    bindRuby(ruby, chooseReading(i));
    box.append(ruby);
    end = stop;
  }
  appendSurface(box, end, chars.length);
  const evidence = unit.web_evidence;
  if (!(evidence && control.displayed === evidence.reading) &&
      !control.cleared && unit.review.length && !unit.review.includes("name_search_unverified") &&
      !unit.review.includes("name_reading_mismatch") &&
      control.displayed === unit.reading &&
      index.unconfirmed_reading_searches?.[sentence.number]?.some(([start, end]) => start === unit.start && end === unit.end)) {
    footnotes.push({anchor: box.lastElementChild, span: [unit.start, unit.end], repeatReading: unit.reading,
      note_ja: unit.reading ? "検索で読みを確認できなかったため、暫定です。" : "検索で読みを確認できませんでした。"});
  }
  return box;
}

function renderReadingFootnotes(sentence, text, notes) {
  const chars = [...sentence.text];
  const groups = [];
  for (const note of notes.sort((a, b) => a.span[0] - b.span[0] || a.span[1] - b.span[1])) {
    let group = groups.at(-1);
    if (!group || note.span[0] >= group.span[1]) {
      group = {span: [...note.span], anchor: note.anchor, explanations: new Set(), sources: new Map()};
      groups.push(group);
    } else if (note.span[1] > group.span[1]) {
      group.span[1] = note.span[1];
      group.anchor = note.anchor;
    }
    group.repeatReading ??= note.repeatReading;
    group.repeatName ??= note.repeatName;
    group.provisionalB ||= note.provisionalB;
    group.explanations.add(note.note_ja);
    for (const source of note.sources ?? []) group.sources.set(source.url, source);
  }
  const lastMarker = new Map();
  const repeated = new Map();
  const footnotes = [];
  for (const group of groups) {
    const surface = chars.slice(...group.span).join("");
    // A first-use label must not follow a shared note to a later occurrence.
    const key = group.provisionalB ? null : group.repeatName ? JSON.stringify(["unverified name", group.repeatName]) :
      group.repeatReading && JSON.stringify([
        surface, group.repeatReading, [...group.explanations].sort(), [...group.sources.keys()].sort(),
      ]);
    let number = key && repeated.get(key);
    if (!number) {
      number = footnotes.length + 1;
      if (key) repeated.set(key, number);
      footnotes.push({explanations: new Set(), sources: new Map()});
    }
    const footnote = footnotes[number - 1];
    for (const explanation of group.explanations) footnote.explanations.add(explanation);
    for (const [url, source] of group.sources) footnote.sources.set(url, source);
    const mark = "*" + number;
    const link = element("a", mark);
    link.href = "#reading-source-" + sentence.number + "-" + number;
    link.setAttribute("aria-label", surface + "の読みの注釈 " + mark);
    const superscript = element("sup", undefined, "reading-source-mark");
    superscript.append(link);
    const anchor = group.anchor?.closest("ruby") ?? group.anchor;
    if (lastMarker.has(anchor)) lastMarker.get(anchor).after(superscript);
    else if (anchor?.matches(".unit")) anchor.append(superscript);
    else if (anchor) anchor.after(superscript);
    else text.append(superscript);
    if (anchor) lastMarker.set(anchor, superscript);
  }
  return footnotes.map(({explanations, sources}, i) => renderReadingSource({
    id: "reading-source-" + sentence.number + "-" + (i + 1),
    mark: "*" + (i + 1),
    note_ja: [...explanations].join(" "),
    sources: [...sources.values()],
  }));
}

function provisionalBFootnotes(sentence, text, state) {
  const firstUses = sentence.units.filter(unit =>
    readingSplits(unit, state).some(option => option.kind === "provisional_b"));
  if (!firstUses.length) return [];
  const boxes = [...text.querySelectorAll(".unit")];
  return firstUses.flatMap(({start, end}) => {
    // Keep the marker at the original word's end even when its layout changes.
    const anchor = boxes.find(({reviewUnit: unit}) => unit && unit.start < end && end <= unit.end);
    return anchor ? [{span: [start, end], anchor, provisionalB: true, note_ja: "暫定B単位"}] : [];
  });
}

function unverifiedNameFootnotes(sentence, text) {
  const original = sentence.units ?? [];
  const failed = original.filter(unit => unit.review.includes("name_search_unverified"));
  if (!failed.length) return [];
  const names = index.unverified_name_searches?.[sentence.number] ?? [];
  const overlaps = (unit, [start, end]) => unit.start < end && start < unit.end;
  const spans = names.concat(failed.filter(unit => !names.some(span => overlaps(unit, span)))
    .map(unit => [unit.start, unit.end]));
  const boxes = [...text.querySelectorAll(".unit")].filter(box => box.reviewUnit);
  const chars = [...sentence.text];
  const mentions = spans.flatMap(span => {
    const candidates = failed.filter(unit => overlaps(unit, span));
    const unresolved = candidates.filter(unit => {
      const current = boxes.filter(box => overlaps(box.reviewUnit, [unit.start, unit.end]));
      if (!current.length || current.some(box => box.readingCleared)) return false;
      const start = current[0].reviewUnit.start, end = current.at(-1).reviewUnit.end;
      const before = original.filter(unit => overlaps(unit, [start, end]));
      return before[0]?.start === start && before.at(-1)?.end === end &&
        before.map(unit => unit.reading ?? "").join("") === current.map(box =>
          (box.reviewUnit.target ? box.displayedReading : box.reviewUnit.reading) ?? "").join("");
    });
    if (!unresolved.length) return [];
    return [{span, anchor: boxes.filter(box => overlaps(box.reviewUnit, span)).at(-1),
      repeatName: chars.slice(...span).join(""), provisional: unresolved.some(unit => unit.reading)}];
  });
  const provisionalNames = new Set(mentions.filter(note => note.provisional).map(note => note.repeatName));
  return mentions.map(note => ({...note,
    note_ja: "この用例の人名の読みは、検索で確認できませんでした。" +
      (provisionalNames.has(note.repeatName) ? "表示の読みは暫定です。" : ""),
  }));
}

function knownNameFootnotes(sentence, text) {
  if (!sentence.known_names?.length) return [];
  const units = new Map([...text.querySelectorAll(".unit")].map(box => [box.reviewUnit?.start, box]));
  return sentence.known_names.flatMap(({span, parts, kind, support}) => {
    const boxes = parts.map(([start, end, reading]) => {
      const box = units.get(start);
      if (box?.reviewUnit?.end === end &&
          (box.reviewUnit.target ? box.displayedReading : box.reviewUnit.reading) === reading) return box;
    });
    return boxes.every(Boolean) ? [{
      span, anchor: boxes.at(-1), repeatReading: parts.map(part => part[2]).join(""),
      note_ja: kind === "wikipedia" ? "Wikipedia：" + support.map(([role, count]) => role + " " + count + "件一致").join("、") :
        kind === "standard_surname" ? "姓の一般的な読み" : "著名人判定（検索なし）",
    }] : [];
  });
}

function savedSearchFootnotes(sentence, text) {
  const originalUnits = sentence.units ?? [];
  const notes = (sentence.search_evidence ?? []).concat(originalUnits.filter(unit => unit.web_evidence)
    .map(unit => ({...unit.web_evidence, span: [unit.start, unit.end]})));
  for (const unit of originalUnits) {
    if (unit.name_reading_mismatch && unit.review.includes("name_reading_mismatch")) {
      notes.push({...unit.name_reading_mismatch, mismatch: true});
    }
  }
  if (!notes.length) return [];
  const boxes = [...text.querySelectorAll(".unit")].filter(box => box.reviewUnit);
  const covering = ([start, end]) => boxes.filter(({reviewUnit: unit}) => unit.start < end && start < unit.end);
  return notes.flatMap(note => {
    const direct = covering(note.span);
    const exact = direct[0]?.reviewUnit.start === note.span[0] && direct.at(-1)?.reviewUnit.end === note.span[1];
    const covered = exact ? direct : covering(note.match_span ?? note.span);
    if (!covered.length) return [];
    let expected = note.reading;
    if (!exact && !note.mismatch) {
      const start = covered[0].reviewUnit.start;
      const end = covered.at(-1).reviewUnit.end;
      const original = originalUnits.filter(unit => unit.start < end && start < unit.end);
      if (original[0]?.start !== start || original.at(-1)?.end !== end ||
          original.some(unit => unit.target && unit.reading == null)) return [];
      expected = original.map(unit => unit.reading ?? "").join("");
    }
    const readings = covered.map(box => box.reviewUnit.target ? box.displayedReading : box.reviewUnit.reading ?? "");
    if ((note.mismatch && !exact) || readings.some(reading => reading == null) || readings.join("") !== expected) {
      if (!note.mismatch || covered.some(box => box.readingCleared)) return [];
      note.note_ja = `人名全体の読み（${hiragana(note.reading)}）を各区切りに割り振れませんでした。 ${note.note_ja}`;
    }
    return [{...note, anchor: covered.find(box => box.reviewUnit.end >= note.span[1]),
      repeatReading: note.reading}];
  });
}

function readingLinkURL(value) {
  if (!/^https?:\/\//i.test(value)) return null;
  try {
    const url = new URL(value);
    return url.username || url.password ? null : url.href;
  } catch {
    return null;
  }
}

function readingSourceLink(label, url, title = "") {
  const link = element("a", label);
  link.href = url;
  if (title) link.title = title;
  link.target = "_blank";
  link.rel = "noopener noreferrer";
  return link;
}

const markdownReadingLink = /(?<![!\\])\[([^\]\r\n]+)\]\((?:<([^<>\s\\]+)>|((?:[^\s()<>\\]|\([^\s()<>\\]*\))+))(?:[ \t]+"([^"\r\n]*)")?\)/gu;

function appendReadingNote(line, note, linkedURLs = new Set()) {
  let cursor = 0;
  for (const match of note.matchAll(markdownReadingLink)) {
    const [, label, bracketed, destination, title] = match;
    const url = readingLinkURL(bracketed ?? destination);
    if (!url) continue;
    line.append(note.slice(cursor, match.index));
    line.append(linkedURLs.has(url) ? label : readingSourceLink(label, url, title));
    linkedURLs.add(url);
    cursor = match.index + match[0].length;
  }
  line.append(note.slice(cursor));
}

function renderReadingSource(note) {
  const line = element("p", note.mark + " ", "sentence-note reading-source");
  line.id = note.id;
  const sources = new Map();
  for (const source of note.sources) {
    const url = readingLinkURL(source.url);
    if (url && !sources.has(url)) sources.set(url, source.title);
  }
  appendReadingNote(line, note.note_ja, new Set(sources.keys()));
  let i = 0;
  for (const [url, title] of sources) {
    const label = sources.size === 1 ? "出典" : "出典" + ++i;
    line.append(" ", readingSourceLink(label, url, title));
  }
  return line;
}

function boundaryJoinToggle(rule, editing, focus) {
  if (!editing) return element("span", "/", "tentative-separator");
  const label = "区切りを残す／結合する";
  const control = button("/", () => {
    if (!canEdit()) return;
    const joins = new Set(activeSession.boundaryJoins);
    if (!joins.delete(rule)) joins.add(rule);
    if (!replaceSession({...activeSession, boundaryJoins: [...joins]})) return;
    draw(focus);
  }, label);
  control.className = "boundary-join-toggle";
  control.dataset.joinRule = rule;
  if (focus) control.dataset.focus = focus;
  control.setAttribute("aria-label", label);
  setBoundaryJoinToggle(control, activeSession.boundaryJoins?.includes(rule));
  return control;
}

function setBoundaryJoinToggle(control, joined) {
  control.textContent = joined ? "=" : "/";
  control.setAttribute("aria-pressed", String(Boolean(joined)));
}

function readingWithdrawsAddition(doc, row, entry) {
  if (!entry.reading_addition) return false;
  const scope = doc.number + ":" + row.number;
  const replacement = edits.get(scope + ":line");
  if (replacement?.op === "replace_units") return !readingAdditionMatches(entry, replacement);
  const [start, end] = entry.span;
  const split = edits.get(scope + ":" + start + ":split");
  if (split?.span?.[1] === end && split.op !== "keep_kana_boundary" && !readingAdditionMatches(entry, split)) return true;
  const provisional = edits.get(scope + ":" + start + ":" + JSON.stringify({provisional: start, cuts: []}));
  if (provisional) return !readingAdditionMatches(entry, provisional);
  for (const part of row.units ?? []) {
    if (part.start >= end) break;
    const prefix = scope + ":" + part.start;
    const grouped = edits.get(prefix + ":provisional-b") ?? edits.get(prefix + ":repeated");
    if (grouped && grouped.span[1] > start) return !readingAdditionMatches(entry, grouped);
  }
  if ([start, end].some(cut => edits.has(dictionaryJoinKey(scope, cut)))) return true;
  const unit = row.units?.find(unit => unit.start === start && unit.end === end && unit.surface === entry.surface);
  if (!unit) return true;
  const layout = readingSplits(unit, doc.state).length ? {split: start, choice: null} : undefined;
  const [key, priorKey] = readingChoiceKeys(doc, row, {...unit, layout});
  const edit = edits.get(key) ?? edits.get(priorKey);
  return edit ? !readingAdditionMatches(entry, edit) : unit.reading !== entry.reading;
}

function combineSplitParts(left, right) {
  const offset = [...left.surface].length;
  const reading = (left.reading ?? "") + (right.reading ?? "") || null;
  const ruby = [...(left.ruby ?? []), ...(right.ruby ?? []).map(([a, b, kana]) => [a + offset, b + offset, kana])];
  return {surface: left.surface + right.surface, reading, ruby,
    choices: ruby.length ? [{reading, ruby}] : []};
}

function renderCandidateSplit(doc, sentence, unit, editing, footnotes) {
  const scope = doc.number + ":" + sentence.number;
  const key = scope + ":" + unit.start + ":split";
  const split = editing ? edits.get(key) : null;
  const current = edits.get(scope + ":" + unit.start);
  const reading = split?.reading ?? (current?.op === "reading" ? current.reading : unit.reading);
  const chars = [...unit.surface];
  const active = split?.cuts ?? [];
  const canToggle = editing && reading && edits.get(doc.number + ":0:scope")?.op !== "skip" &&
    edits.get(scope + ":scope")?.op !== "skip";
  function marker(cut) {
    const selected = active.includes(cut);
    const mark = selected ? "/" : "=";
    const label = "辞書候補の分割 · " + chars.slice(0, cut).join("") + "｜" + chars.slice(cut).join("");
    if (!canToggle) return element("span", mark, "tentative-separator");
    const focus = key + ":cut:" + cut;
    const node = button(mark, () => {
      const cuts = (selected ? active.filter(at => at !== cut) : [...active, cut]).sort((a, b) => a - b);
      const parts = cuts.length && allocateCandidateSplit(unit, cuts, reading, doc.split_readings ?? {});
      record(key, cuts.length ? {op: "split_dictionary_candidate", doc: doc.number, sentence: sentence.number,
        span: [unit.start, unit.end], prior: unit.reading, cuts, reading, ...(parts ? {units: parts} : {})} : null);
      draw(focus);
    }, label);
    node.className = "boundary-join-toggle reading-split-toggle";
    node.dataset.focus = focus;
    node.setAttribute("aria-label", label);
    node.setAttribute("aria-pressed", String(selected));
    return node;
  }
  const marks = chars.slice(1).map((_, index) => index + 1)
    .filter(cut => !insideNamePart(sentence, unit.start + cut));
  if (!split) {
    const markers = marks.map(cut => ({cut, node: marker(cut)}));
    return renderUnit(doc, sentence, unit, editing, footnotes, markers);
  }
  const fragment = document.createDocumentFragment();
  const edges = [0, ...active, chars.length];
  // Recover only what the original reading assigned to these exact digit spans.
  // Recompute from the saved cuts so older sessions get the same choices.
  const history = {};
  if (split.units?.some(part => digitRun(part.surface))) {
    allocateCandidateSplit(unit, active, reading, doc.split_readings ?? {}, history);
  }
  for (const [i, end] of edges.slice(1).entries()) {
    const start = edges[i];
    if (start) fragment.append(marker(start));
    const surface = chars.slice(start, end).join("");
    const assigned = split.units?.[i]?.reading ?? null;
    const markers = marks.filter(cut => start < cut && cut < end).map(cut => ({cut: cut - start, node: marker(cut)}));
    const numeric = history.numbers?.[start + ":" + end];
    const target = Boolean(numeric || assigned && requiresReading(surface));
    const ruby = target && assigned ? [[0, end - start, assigned]] : [];
    const part = {surface, start: unit.start + start, end: unit.start + end,
      reading: assigned, ruby, choices: [], target, changes: ["Boundary correction"], review: []};
    const editable = canToggle && Boolean(split.units);
    const original = split.allocated?.[i].reading ?? assigned;
    const choices = numeric ? [null, numeric] : target ? orderedReadingChoices({surface, reading: original,
      choices: [...new Set([original, ...(doc.split_readings?.[surface] ?? []), assigned])].map(reading => ({reading}))
    }) : [];
    const focus = key + ":part:" + start;
    const marked = split.marks?.some(([a]) => a === part.start) ?? false;
    function toggle(reading) {
      const select = target && reading !== undefined;
      const {marks = [], ...action} = select ? selectCandidateReading(split, i, reading) : split;
      const next = marked || select ? marks.filter(([a]) => a !== part.start) : [...marks, [part.start, part.end]];
      if (next.length) action.marks = next.sort(([a], [b]) => a - b);
      record(key, action);
      draw(target ? focus + ":0" : focus);
    }
    const label = surface + (marked ? "の詳細処理を取り消す" : "を詳細処理に送る");
    const node = renderUnit(doc, sentence, part, editable && target, footnotes, markers, () => ({
      key: focus, choices, edited: numeric ? Boolean(assigned) : assigned !== original, cleared: marked, displayed: marked ? null : assigned,
      next: () => {
        if (numeric && marked) return toggle(assigned);
        const next = marked ? 0 : choices.indexOf(assigned) + 1;
        toggle(choices[numeric ? next % choices.length : next]);
      },
      clear: marked ? undefined : () => toggle(),
    }));
    if (editable && reviewMarkOperation(part)) bindMarkButton(node, focus, marked, label, toggle);
    fragment.append(node);
  }
  return fragment;
}

function visibleSplits(doc, sentence, unit) {
  const options = readingSplits(unit, doc.state);
  if (!sentence.nameComponents?.length) return options;
  const edit = edits.get(doc.number + ":" + sentence.number + ":" + unit.start + ":split");
  return options.filter(option => option.required || option.kind === "provisional_b" ||
    edit?.choice === option.choice ||
    !splitOffsets(option.parts).some(cut => insideNamePart(sentence, unit.start + cut)));
}

// The B partition carries the complete dictionary reading. The review of this
// occurrence starts with the digits blank and records an opt-in separately.
function provisionalPart(part, reading = part.reading) {
  if (!reading || !digitRun(part.surface)) return part;
  return {...part, target: true, reading: null, ruby: [], choices: [{reading: null, ruby: []},
    {reading, ruby: [[0, [...part.surface].length, reading]]}]};
}

function renderReadingSplit(doc, sentence, unit, editing, footnotes) {
  const scope = doc.number + ":" + sentence.number;
  const key = scope + ":" + unit.start + ":split";
  const options = visibleSplits(doc, sentence, unit);
  if (doc.state === "bulk" && [...unit.surface].length > 1 && !options.some(option => option.required) &&
      isDictionaryCandidateUnit(sentence, unit) && edits.get(key)?.op !== "split_reading") {
    return renderCandidateSplit(doc, sentence, unit, editing, footnotes);
  }
  if (!options.length) return renderUnit(doc, sentence, unit, editing, footnotes);
  const canToggle = editing && edits.get(doc.number + ":0:scope")?.op !== "skip" &&
    edits.get(scope + ":scope")?.op !== "skip";
  const decision = canToggle ? edits.get(key) : null;
  const split = decision?.op === "split_reading" && options.find(option => option.choice === decision.choice);
  const activeCuts = split ? decision.cuts ?? splitOffsets(split.parts) : [];
  function marker(option, selected, cut) {
    const mark = selected ? "/" : option.required && !decision ? "?" : "=";
    const description = option.parts.map(part => part.reading ?
      part.surface + "（" + hiragana(part.reading) + "）" : part.surface).join("｜");
    const label = option.kind === "provisional_b"
      ? "暫定B単位の区切りを切り替え · " + [...unit.surface].slice(0, cut).join("") + "｜" + [...unit.surface].slice(cut).join("")
      : (mark === "?" ? "要確認 · " : "") +
      (["dictionary_candidate", "document_candidate"].includes(option.kind)
        ? "辞書候補の分割 · " : "区切りを切り替え · ") + description;
    if (!canToggle) {
      const node = element("span", mark, "tentative-separator");
      node.title = label;
      return node;
    }
    const focus = key + ":" + option.choice + ":" + cut;
    const node = button(mark, () => {
      const edit = readingSplitEdit(option, cut, activeCuts, mark, doc.state);
      record(key, edit ? {...edit, doc: doc.number, sentence: sentence.number, span: [unit.start, unit.end]} : null);
      draw(focus);
    }, label);
    node.className = "boundary-join-toggle reading-split-toggle";
    node.dataset.focus = focus;
    node.setAttribute("aria-label", label);
    node.setAttribute("aria-pressed", String(selected));
    return node;
  }
  if (!split) {
    const byCut = new Map();
    for (const option of options) {
      for (const cut of splitOffsets(option.parts)) if (!byCut.has(cut)) byCut.set(cut, option);
    }
    const markers = [...byCut].map(([cut, option]) => ({cut, node: marker(option, false, cut)}))
      .sort((a, b) => a.cut - b.cut);
    return renderUnit(doc, sentence, {...unit, layout: {split: unit.start, choice: null}}, editing, footnotes, markers);
  }
  const fragment = document.createDocumentFragment();
  const offsets = splitOffsets(split.parts);
  const layout = {split: unit.start, choice: split.choice, ...(decision.cuts ? {cuts: decision.cuts} : {})};
  const groups = [{start: 0, part: split.parts[0], markers: []}];
  for (const [i, cut] of offsets.entries()) {
    const part = split.parts[i + 1];
    if (activeCuts.includes(cut)) groups.push({start: cut, part, markers: []});
    else {
      const group = groups.at(-1);
      group.markers.push({cut: cut - group.start, node: marker(split, false, cut)});
      group.part = combineSplitParts(group.part, part);
    }
  }
  for (const {start: offset, part, markers} of groups) {
    if (offset) fragment.append(marker(split, true, offset));
    const start = unit.start + offset;
    const end = start + [...part.surface].length;
    const piece = {...part, start, end, target: part.target ?? Boolean(part.ruby?.length),
      ruby: part.ruby ?? [], choices: part.choices ?? [], changes: ["Boundary correction"],
      review: split.kind === "missing_kana_number" ? [] : unit.review, layout};
    fragment.append(renderUnit(doc, sentence, split.kind === "provisional_b" ? provisionalPart(piece) : piece,
      editing, footnotes, markers));
  }
  return fragment;
}

function joinedChoices(left, right) {
  const shift = right.start - left.start;
  const choices = unit => [{reading: unit.reading, ruby: unit.ruby}, ...unit.choices];
  const all = new Map();
  for (const a of choices(left)) for (const b of choices(right)) {
    if ((!a.reading && left.target) || (!b.reading && right.target)) continue;
    const reading = (a.reading ?? "") + (b.reading ?? "");
    if (reading && !all.has(reading)) {
      all.set(reading, {reading, ruby: [...a.ruby, ...b.ruby.map(([x, y, kana]) => [x + shift, y + shift, kana])]});
    }
  }
  return [...all.values()];
}

function renderTentativeBoundary({units, spans, joins = []}, editing, completed, sentence) {
  const fragment = document.createDocumentFragment();
  for (const [i, [start, end, surface]] of units.entries()) {
    if (i && !completed) {
      const choice = joins.find(item => item.cut === start);
      if (choice) fragment.append(boundaryJoinToggle(choice.rule, editing));
      else {
        const separator = element("span", "｜", "tentative-separator");
        separator.setAttribute("aria-hidden", "true");
        fragment.append(separator);
      }
    }
    const unit = element("span", undefined, completed ? "unit" : "tentative-unit");
    if (!completed && spans.some(([a, b]) => start < b && a < end)) unit.classList.add("tentative-target");
    unit.append(renderSourceText(surface, start, sentence));
    fragment.append(unit);
  }
  return fragment;
}

function renderBoundaryUnit(doc, sentence, unit, editing, footnotes, linked) {
  const item = linked.get(sentence.number + ":" + unit.start);
  if (item?.group.provisional) {
    return renderRepeatedExpression(doc, sentence, item.group, item.member, item.number, footnotes, editing);
  }
  return renderReadingSplit(doc, sentence, unit, editing, footnotes);
}

function renderBoundaryReadings(doc, sentence, editing, footnotes, linked) {
  const fragment = document.createDocumentFragment();
  const units = sentence.units;
  const {joins = [], spans = []} = sentence.tentative_boundary;
  const choices = new Map(joins.map(choice => [choice.cut, choice.rule]));
  for (let i = 0; i < units.length; i++) {
    const left = units[i], right = units[i + 1];
    const rule = choices.get(right?.start);
    if (!rule) {
      const item = linked.get(sentence.number + ":" + left.start);
      const end = item?.member.span[1] ?? left.end;
      const rendered = item
        ? renderRepeatedExpression(doc, sentence, item.group, item.member, item.number, footnotes, editing)
        : renderReadingSplit(doc, sentence, left, editing, footnotes);
      while (units[i + 1]?.start < end) i++;
      if (!choices.size && spans.some(([a, b]) => left.start < b && a < end)) {
        for (const unit of rendered instanceof DocumentFragment ? rendered.querySelectorAll(".unit") : [rendered]) {
          unit.classList.add("tentative-target");
        }
      }
      fragment.append(rendered);
      continue;
    }
    const toggle = boundaryJoinToggle(rule, editing, "boundary:" + sentence.number + ":" + right.start);
    if (editing && activeSession.boundaryJoins?.includes(rule)) {
      const choices = joinedChoices(left, right);
      const first = choices[0];
      const shift = right.start - left.start;
      fragment.append(renderUnit(doc, sentence, {
        ...left, end: right.end, surface: left.surface + right.surface, reading: first?.reading ?? null,
        ruby: first?.ruby ?? [], target: left.target || right.target, choices, web_evidence: null, rendaku_separate: false,
        layout: {rule, join: true},
        changes: [...new Set([...left.changes, ...right.changes, "Boundary correction"])],
        review: [...left.review, ...right.review]
      }, editing, footnotes, [{cut: shift, node: toggle}]));
    } else {
      fragment.append(renderUnit(doc, sentence, {...left, layout: {rule, join: false}}, editing, footnotes), toggle,
        renderUnit(doc, sentence, {...right, layout: {rule, join: false}}, editing, footnotes));
    }
    i++;
  }
  return fragment;
}

function dictionaryJoinKey(scope, cut) {
  return scope + ":" + cut + ":dictionary-join";
}

function renderDictionaryBoundaries(doc, sentence, editing, footnotes, linked) {
  const fragment = document.createDocumentFragment();
  const scope = doc.number + ":" + sentence.number;
  const offered = new Set(sentence.dictionary_joins.filter(choice => !sentence.units.some(unit =>
    unit.provisional_b && choice.start < unit.end && unit.start < choice.end &&
    (linked.has(sentence.number + ":" + unit.start) || edits.get(scope + ":" + unit.start + ":split")?.op === "split_reading"))).map(choice => choice.cut));
  const units = sentence.units;
  const selected = cut => editing && edits.has(dictionaryJoinKey(scope, cut));
  function marker(cut) {
    if (!editing) return element("span", "/", "tentative-separator");
    const key = dictionaryJoinKey(scope, cut);
    const label = "区切りを残す／結合する";
    const node = button("/", () => {
      record(key, selected(cut) ? null : {
        op: "join_dictionary_boundaries", doc: doc.number, sentence: sentence.number, cuts: [cut]
      });
      draw(key);
    }, label);
    node.className = "boundary-join-toggle";
    node.dataset.focus = key;
    node.setAttribute("aria-label", label);
    setBoundaryJoinToggle(node, selected(cut));
    return node;
  }
  for (let i = 0; i < units.length; i++) {
    let unit = units[i];
    const item = linked.get(sentence.number + ":" + unit.start);
    if (item?.group.learned && item.member.units.length === 1 && !offered.has(unit.start) && !offered.has(unit.end)) {
      fragment.append(renderRepeatedExpression(doc, sentence, item.group, item.member, item.number, footnotes, editing));
      continue;
    }
    if (offered.has(unit.start)) fragment.append(marker(unit.start));
    const markers = [];
    const cuts = [];
    while (i + 1 < units.length && offered.has(units[i + 1].start) && selected(units[i + 1].start)) {
      const right = units[++i];
      const choices = joinedChoices(unit, right);
      const first = choices[0];
      markers.push({cut: right.start - unit.start, node: marker(right.start)});
      cuts.push(right.start);
      unit = {...unit, end: right.end, surface: unit.surface + right.surface, reading: first?.reading ?? null,
        ruby: first?.ruby ?? [], target: unit.target || right.target, choices, web_evidence: null, rendaku_separate: false,
        changes: [...new Set([...unit.changes, ...right.changes, "Boundary correction"])],
        review: [...unit.review, ...right.review]};
    }
    if (cuts.length) {
      fragment.append(renderUnit(doc, sentence, {...unit, layout: {dictionary: cuts}}, editing, footnotes, markers));
    } else if (!unit.provisional_b && !isDictionaryCandidateUnit(sentence, unit) &&
        (offered.has(unit.start) || offered.has(unit.end))) {
      fragment.append(renderUnit(doc, sentence, unit, editing, footnotes));
    } else {
      fragment.append(renderBoundaryUnit(doc, sentence, unit, editing, footnotes, linked));
    }
  }
  return fragment;
}

function scopeActions(doc, sentence = null) {
  const box = element("div", undefined, "actions");
  const scope = doc.number + ":" + (sentence?.number || 0) + ":scope";
  const existing = edits.get(scope)?.op;
  const data = {doc: doc.number, ...(sentence ? {sentence: sentence.number} : {})};
  const target = sentence ? "この文" : "この文書全体";
  const originallySkipped = sentence ? sentence.status.startsWith("skip_") : Boolean(doc.skipped);
  const skipOp = originallySkipped ? "unskip" : "skip";
  const skipAction = originallySkipped ? "スキップ解除" : "スキップ";

  function toggle(icon, label, action, pressed, op) {
    const undo = existing === op;
    const focus = scope + ":" + op;
    const control = button(icon, () => {
      if (op === "exclude" && !undo &&
          !confirm(target + "を除外対象にしますか？ 提出後に確定した除外は元に戻せません。")) return;
      if (sentence && existing === "unskip") {
        const prefix = doc.number + ":" + sentence.number + ":";
        const changes = [...edits.keys()].filter(key => key.startsWith(prefix) && key !== scope);
        const draft = prefix + "line";
        if ((changes.length || editors.has(draft)) && op !== "exclude" &&
            !confirm("スキップ解除と、この文の未提出の修正を取り消しますか？")) return;
        for (const key of changes) edits.delete(key);
        editors.delete(draft);
      }
      record(scope, undo ? null : {op, ...data});
      draw(focus);
    }, undo ? action + "を取り消す" : action);
    control.className = "scope-toggle";
    control.dataset.action = op;
    control.dataset.focus = focus;
    control.setAttribute("aria-label", target + "の" + label);
    control.setAttribute("aria-pressed", String(pressed));
    return control;
  }

  box.append(
    toggle("⏭︎", "スキップ", skipAction, originallySkipped ? existing !== "unskip" : existing === "skip", skipOp),
    toggle("⊘", "除外", "除外", existing === "exclude", "exclude"),
  );
  return box;
}

function bulkClearedRanges(doc, sentence, units) {
  const prefix = doc.number + ":" + sentence.number + ":";
  const bySpan = new Map(units.map(unit => [[unit.start, unit.end].join(":"), unit]));
  const marked = new Set();
  for (const [key, op] of edits) {
    if (!key.startsWith(prefix)) continue;
    if (op.op === "split_dictionary_candidate") {
      for (const span of op.marks ?? []) marked.add(bySpan.get(span.join(":")));
      continue;
    }
    if (!isReviewRangeEdit(op.op)) continue;
    if (op.op === "mark_group") {
      for (const [start, end] of op.marks ?? [op.span]) {
        for (const unit of units) if (start <= unit.start && unit.end <= end) marked.add(unit);
      }
      continue;
    }
    const unit = bySpan.get(op.span.join(":"));
    if (!unit || (op.layout && JSON.stringify(unit.layout) !== JSON.stringify(op.layout))) continue;
    if (!op.layout && unit.layout?.choice != null) continue;
    marked.add(unit);
  }
  const ranges = [];
  for (const unit of units) {
    if (!marked.has(unit)) continue;
    const last = ranges.at(-1);
    if (last?.end === unit.start) last.end = unit.end;
    else ranges.push({start: unit.start, end: unit.end});
  }
  const box = element("div", undefined, "range-actions");
  const source = [...sentence.text];
  for (const {start, end} of ranges) {
    box.append(element("div", "詳細処理の範囲 " + source.slice(start, end).join("")));
  }
  for (const [key, op] of edits) {
    if (key.startsWith(prefix) && op.op === "split_dictionary_candidate" && !op.units) {
      box.append(element("div", "詳細処理の範囲 " + source.slice(...op.span).join("") +
        " · 読みを割り振れません（" + hiragana(op.reading) + "）"));
    }
  }
  return box;
}

function detailWork(scope) {
  const prefix = scope + ":";
  return {
    changes: [...edits].filter(([key, op]) => key.startsWith(prefix) && isAnnotationEdit(op)).map(([key]) => key),
    drafts: [...editors.keys()].filter(key => key.startsWith(prefix)),
  };
}

function detailComment(doc, sentence) {
  const scope = doc.number + ":" + sentence.number;
  const key = scope + ":review-comment";
  const box = element("div", undefined, "review-comment");
  const label = element("label", "コメント");
  const field = element("textarea");
  field.rows = 2;
  field.maxLength = 2000;
  field.value = edits.get(key)?.comment ?? "";
  field.dataset.focus = key;
  field.setAttribute("aria-label", "文 " + sentence.number + " のコメント");
  const clear = button("クリア", () => {
    record(key, null);
    draw(key);
  });
  clear.disabled = !field.value;
  function updateComment(event) {
    if (event.isComposing) return;
    const prior = edits.get(key)?.comment;
    const comment = field.value.trim();
    if (!prior && comment) {
      const {changes, drafts} = detailWork(scope);
      if ((changes.length || drafts.some(key => !editors.get(key).historyOnly)) &&
          !confirm("コメントを提出すると、この行の区切り・読みの編集と辞書登録の指定は提出されません。続けますか？")) {
        field.value = "";
        return;
      }
    }
    if (!prior && !comment) return;
    const caret = field.selectionStart;
    record(key, comment ? {op: "review_comment", doc: doc.number, sentence: sentence.number, comment} : null);
    clear.disabled = !comment;
    if (Boolean(prior) !== Boolean(comment)) {
      const value = field.value;
      draw(key).then(() => {
        const replacement = reader.querySelector('[data-focus="' + CSS.escape(key) + '"]');
        if (!replacement || document.activeElement !== replacement) return;
        replacement.value = value;
        replacement.setSelectionRange(caret, caret);
      });
    }
  }
  field.addEventListener("input", updateComment);
  field.addEventListener("compositionend", updateComment);
  label.append(field);
  box.append(label, clear);
  return box;
}

function confirmRegistrationBoundaryChange() {
  const dialog = $("registration-boundary-confirm");
  dialog.returnValue = "cancel";
  return new Promise(resolve => {
    dialog.addEventListener("close", () => resolve(dialog.returnValue === "change"), {once: true});
    dialog.showModal();
  });
}

function detailRangeEditor(doc, sentence, {span, preferred_surfaces: preferred, original_reading: originalReading}, onChange) {
  const key = doc.number + ":" + sentence.number + ":" + span[0] + ":review-range";
  const saved = edits.get(key);
  const box = element("div", undefined, "detail-range");
  const original = sentence.units.filter(u => span[0] <= u.start && u.end <= span[1])
    .map(({surface, reading}) => ({surface, reading}));
  const chars = [...sentence.text].slice(...span);
  if (!original.length || surfaceText(original) !== chars.join("")) return box;
  const status = element("p", undefined, "warning");
  status.setAttribute("role", "status");
  const rows = element("div", undefined, "range-readings");
  const markers = element("div", undefined, "range-markers");
  const baseline = saved?.units ?? original;
  const units = structuredClone(baseline);
  const local = editors.get(key);
  const draft = local?.units ? local : {units, reference: structuredClone(units), history: local?.history ?? rememberRangeReadings(original),
    register: saved?.register ?? []};
  if (originalReading && !draft.history.numbers && original.some(u => digitRun(u.surface))) {
    allocateRangeReadings(original.map(u => u.surface), [{reading: originalReading}], doc.split_readings ?? {}, null, draft.history);
  }
  if (!saved && !editors.has(key) && preferred && preferred.join("") === chars.join("") &&
      JSON.stringify(preferred) !== JSON.stringify(original.map(unit => unit.surface))) {
    draft.units = repartitionDetail(preferred, original, original, draft.history, doc.split_readings ?? {}).units;
    draft.warning = "読みを確認してください。";
    editors.set(key, draft);
  }
  draft.register ??= [];
  const validUnits = () => {
    let start = span[0];
    return draft.units.every(unit => {
      const registered = draft.register.some(([lo]) => lo === start);
      start += [...unit.surface].length;
      return (unit.reading ? /^[ァ-ヺー]+$/u.test(unit.reading) : !registered) && validReading(unit);
    });
  };
  function saveRange(warning = "") {
    draft.warning = warning || (validUnits() ? "" : "読みを確認してください。");
    status.textContent = draft.warning;
    if (draft.warning) {
      editors.set(key, draft);
      rememberWork();
    } else {
      // Keep local split history even if the edit now matches the published layout.
      if (draft.history) editors.set(key, {historyOnly: true, history: draft.history});
      else editors.delete(key);
      record(key, printUnits(draft.units) === printUnits(original) && !draft.register.length ? null : {
        op: "replace_range", doc: doc.number, sentence: sentence.number, span, units: structuredClone(draft.units),
        ...(draft.register.length ? {register: structuredClone(draft.register)} : {})
      });
    }
    onChange();
  }
  function render() {
    box.replaceChildren();
    markers.replaceChildren();
    rows.replaceChildren();
    status.textContent = draft.warning ?? "";
    const cuts = new Set();
    let offset = 0;
    for (const unit of draft.units.slice(0,-1)) {
      offset += [...unit.surface].length;
      cuts.add(offset);
    }
    for (const [i, char] of chars.entries()) {
      markers.append(element("span", char));
      if (i === chars.length-1) continue;
      const at = i + 1;
      const marker = button(cuts.has(at) ? "/" : "=", async () => {
        const cut = span[0] + at;
        const affected = ([start, end]) => cuts.has(at) ? start === cut || end === cut : start < cut && cut < end;
        if (draft.register.some(affected) && !await confirmRegistrationBoundaryChange()) return;
        if (!box.isConnected || !canEdit()) return;
        draft.register = draft.register.filter(unit => !affected(unit));
        if (!draft.warning && validUnits()) {
          draft.reference = structuredClone(draft.units);
          draft.history = rememberRangeReadings(draft.units, draft.history);
        }
        if (!cuts.delete(at)) cuts.add(at);
        const edges = [0, ...[...cuts].sort((a,b) => a-b), chars.length];
        const surfaces = edges.slice(0,-1).map((start,j) => chars.slice(start,edges[j+1]).join(""));
        const result = repartitionDetail(surfaces, draft.reference, original, draft.history, doc.split_readings ?? {});
        draft.units = result.units;
        saveRange(result.ambiguous ? "元の読みを一意に振り分けられません。読みを確認してください。" : "");
        render();
        markers.querySelectorAll("button")[i]?.focus();
      }, char + " と " + chars[i+1] + (cuts.has(at) ? " を結合" : " を分割"));
      marker.className = "boundary-join-toggle";
      markers.append(marker);
    }
    let start = span[0];
    for (const unit of draft.units) {
      const end = start + [...unit.surface].length;
      const range = [start, end];
      start = end;
      const matches = ([a,b]) => a === range[0] && b === range[1];
      const item = element("div", undefined, "range-reading-unit");
      const label = element("label", unit.surface + " ");
      const field = element("input");
      field.value = unit.reading ?? "";
      if (allowsNoReading(unit.surface)) field.placeholder = "読みなし";
      field.setAttribute("aria-label", unit.surface + " の読み");
      label.append(field);
      item.append(label);
      rows.append(item);
      const numeric = digitRun(unit.surface);
      field.addEventListener("input", () => {
        unit.reading = katakana(field.value.trim()) || null;
        if (!numeric) updateRegistration();
        saveRange();
      });
      if (numeric) {
        const offset = (range[0] - span[0]) + ":" + (range[1] - span[0]);
        const recovered = draft.history.numbers?.[offset] ?? draft.history.parts[offset];
        if (recovered) item.append(button(hiragana(recovered), () => {
          unit.reading = unit.reading === recovered ? null : recovered;
          field.value = unit.reading ?? "";
          saveRange();
        }, unit.surface + " の元の読みと読みなしを切り替え"));
        continue;
      }
      const registration = element("label");
      const checkbox = element("input");
      checkbox.type = "checkbox";
      checkbox.setAttribute("aria-label", unit.surface + "の辞書登録");
      checkbox.checked = draft.register.some(matches);
      const existing = element("small", "同じ表記・同じ読みの項目が辞書にあります", "existing-dictionary-reading");
      const known = doc.split_readings?.[unit.surface];
      const validEntry = () => /^[ァ-ヺー]+$/u.test(unit.reading ?? "") && validReading(unit);
      function updateRegistration() {
        existing.hidden = !known?.includes(unit.reading) && !activeDictionaryPairs.has(registrationKey(unit.surface, unit.reading));
        checkbox.disabled = !validEntry() && !checkbox.checked;
      }
      updateRegistration();
      checkbox.addEventListener("change", () => {
        draft.register = draft.register.filter(registered => !matches(registered));
        if (checkbox.checked) draft.register.push(range);
        saveRange();
      });
      registration.append(checkbox, document.createTextNode(" 辞書登録"));
      item.append(registration, existing);
    }
    box.append(markers, rows, element("small", "元の読み " +
      (originalReading ?? original.map(unit => unit.reading ?? "").join(""))),
      status);
  }
  render();
  return box;
}

function sentenceAnnotationEdits(doc, sentence) {
  return [...edits].filter(([, op]) => op.doc === doc.number && op.sentence === sentence.number && isAnnotationEdit(op));
}

function requiredBoundaryChoices(doc, sentence) {
  return new Set((sentence.units ?? []).flatMap(unit => readingSplits(unit, doc.state)
    .filter(option => option.required).map(option => unit.start + ":" + option.choice)));
}

function resolvesRequiredBoundary(op, required) {
  return ["split_reading", "keep_kana_boundary"].includes(op.op) && required.has(op.span[0] + ":" + op.choice);
}

function openSentenceEditor(doc, sentence, text, key) {
  if (editors.has(key)) return;
  if (sentenceAnnotationEdits(doc, sentence).some(([, op]) => isReviewRangeEdit(op.op))) {
    notice("読みの取り消しや詳細処理の指定を解除してから編集してください。");
    return;
  }
  const rendered = [...text.querySelectorAll(".unit")].map(node => node.reviewUnit).filter(Boolean);
  const units = [];
  if (rendered.length) {
    for (const unit of rendered) units.push({surface: unit.surface, reading: readingChoice(doc, sentence, unit, 0).displayed});
  } else if (sentence.tentative_boundary?.units.length) {
    const joins = new Map(sentence.tentative_boundary.joins?.map(({cut, rule}) => [cut, rule]));
    for (const [start, , surface] of sentence.tentative_boundary.units) {
      if (units.length && activeSession.boundaryJoins?.includes(joins.get(start))) units.at(-1).surface += surface;
      else units.push({surface});
    }
  } else units.push({surface: sentence.text});
  editors.set(key, {value: printUnits(edits.get(key)?.units ?? units)});
  rememberWork();
  draw();
}

function editorView(doc, sentence) {
  const key = doc.number + ":" + sentence.number + ":line";
  const state = editors.get(key);
  const saved = edits.get(key);
  const box = element("div", undefined, "editor");
  const revert = () => {
    if (!canEdit()) return;
    for (const [editKey] of sentenceAnnotationEdits(doc, sentence)) edits.delete(editKey);
    editors.delete(key);
    const rules = new Set(sentence.tentative_boundary?.joins?.map(({rule}) => rule));
    const boundaryJoins = activeSession.boundaryJoins?.filter(rule => !rules.has(rule));
    replaceSession({...activeSession, boundaryJoins, edits: [...edits], editors: [...editors]});
    draw();
  };
  if (!state) {
    if (saved?.units) box.append(element("output", printUnits(saved.units)), button("リバート", revert));
    return box;
  }
  const field = element("textarea");
  field.rows = 3;
  field.value = state.value;
  field.setAttribute("aria-label", "表記と読み");
  field.addEventListener("input", () => { state.value = field.value; rememberWork(); });
  const warning = element("p", undefined, "warning");
  warning.setAttribute("role", "alert");
  const comment = element("input");
  comment.placeholder = "読みの例外を認める理由";
  comment.setAttribute("aria-label", comment.placeholder);
  comment.value = state.comment || "";
  comment.addEventListener("input", () => { state.comment = comment.value; rememberWork(); });
  const accept = () => {
    try {
      const units = parseUnits(field.value);
      if (surfaceText(units) !== sentence.text) throw new Error("表記が原文と一致しません。");
      const original = new Set((sentence.units || []).map(unit => printUnits([unit])));
      const unusual = units.filter(unit => !original.has(printUnits([unit])) && !validReading(unit));
      if (unusual.length && !comment.value.trim()) {
        throw new Error("読みと表記の対応を確認してください。例外として確定する場合は理由を入力してください。");
      }
      if (unusual.length && !confirm("読みの例外を適用しますか？")) return;
      if (!canEdit()) return;
      const required = requiredBoundaryChoices(doc, sentence);
      const previous = sentenceAnnotationEdits(doc, sentence);
      const resolutions = previous.filter(([, op]) => resolvesRequiredBoundary(op, required));
      if (resolutions.length !== required.size) throw new Error("「?」を「=」か「/」にしてから編集してください。");
      for (const [editKey] of previous) edits.delete(editKey);
      for (const [editKey, op] of resolutions) edits.set(editKey, op);
      storeEdit(key, {op: "replace_units", doc: doc.number, sentence: sentence.number, units,
        ...(unusual.length ? {override: {reason: comment.value.trim(), ranges: unusual.map(item => {
          const i = units.indexOf(item);
          const start = units.slice(0, i).reduce((length, unit) => length + [...unit.surface].length, 0);
          return [start, start + [...item.surface].length];
        })}} : {})});
      editors.delete(key);
      rememberWork();
      draw();
    } catch (error) { warning.textContent = error.message; }
  };
  field.addEventListener("keydown", event => {
    // A composing Enter can still report key code 229 after composition ends.
    if (event.key !== "Enter" || event.shiftKey || event.isComposing || event.keyCode === 229) return;
    event.preventDefault();
    accept();
  });
  const actions = element("div", undefined, "actions");
  actions.append(button("OK", accept), button("キャンセル", () => { editors.delete(key); rememberWork(); draw(); }),
    button("リバート", revert));
  box.append(field, comment, actions, warning);
  return box;
}

function screenedPlaceholder(number, sentence) {
  const placeholder = element("div", undefined, "excluded-placeholder");
  placeholder.append(element("div", "事前スクリーニングで除外"));
  const command = "python3 scripts/inspect_yomi_screening.py " + number +
    (sentence === undefined ? "" : " --sentence " + sentence);
  const local = element("div");
  local.append(document.createTextNode("ローカルで確認 "), element("code", command));
  placeholder.append(local);
  return placeholder;
}

function groupLayouts(units) {
  return JSON.stringify(units.map(unit => unit.surface));
}

function renderRepeatedExpression(doc, sentence, group, member, number, footnotes, editing) {
  const box = element("span", undefined, "repeated-expression");
  const units = repeatedUnits(group, member);
  const splitKey = doc.number + ":" + sentence.number + ":" + member.span[0] + ":split";
  const candidateSplit = member.candidateSplit;
  const individual = Boolean(member.edit?.individual || candidateSplit);
  let content = group.learned ? box : element("span", undefined, "repeated-group-range");
  if (!group.learned) {
    content.classList.toggle("detached", individual);
    box.append(content);
  }
  // Keep one continuous bracket under inline boundary controls, excluding the group number.
  const name = sentence.nameRanges?.find(([a, b]) => a === member.span[0] && b === member.span[1]);
  if (name) {
    const mark = nameSearchMark(name[2], true, true);
    content.append(mark);
    content = mark;
    sentence = {...sentence, nameRanges: null};
  }
  const count = linkedMembers(group).length;
  const scope = group.contextual ? "この箇所だけ変更" : group.learned ? "過去の区切りを適用" :
    individual ? "この箇所だけ別扱い" : "文書内" + count + "箇所に適用";
  const choices = [...group.layouts, ...group.suggestedLayouts.map(item => item.parts)];
  const layouts = new Map(choices.map(layout => [groupLayouts(layout), layout]));
  // Document candidate joins retain the original units, unlike inferred splits.
  const observed = new Set(group.members.flatMap(peer => splitOffsets(peer.units.flatMap(unit =>
    unit.split_suggestions?.find(option => option.kind === "document_candidate")?.units ?? [unit]))));
  for (const option of group.suggestedLayouts) {
    if (option.loop) for (const cut of splitOffsets(option.parts)) observed.add(cut);
  }
  const currentCuts = splitOffsets(units);
  // Candidate cuts must use the same linked operation as attested boundaries.
  // Keep the old individual split editor only for already saved split operations.
  const free = !group.learned && !group.provisional && group.members.find(peer =>
    peer.units.length === 1 && isDictionaryCandidateUnit(
      doc.sentences.find(row => row.number === peer.sentence), peer.units[0]));
  const alternatives = free ? [...group.surface].slice(1).map((_, i) => i + 1) :
    [...new Set([...layouts.values()].flatMap(splitOffsets))].sort((a, b) => a - b);
  box.title = group.surface + " · " + scope;
  if (!group.defaultUnits && !member.edit) {
    box.title += " · 元の区切りまたは読みが箇所によって異なります。";
    box.classList.add("reading-review");
  }
  const baseline = group.defaultUnits ?? member.units;
  box.classList.toggle("stage-change", (!group.contextual && group.layouts.length > 1) ||
    Boolean(member.edit && printUnits(units) !== printUnits(baseline)));

  const reviewOffsets = repeatedReviewOffsets(member);
  function save(parts, focus, separate = individual, offsets = reviewOffsets, history) {
    if (!canEdit()) return;
    const changes = repeatedChanges(doc, group, member, parts, separate, offsets);
    if (!changes) return notice("詳細処理の範囲をまたいで結合するには、先に印を外してください。");
    const reset = !offsets.size && !separate && (group.learned || group.provisional || group.defaultUnits) &&
      printUnits(parts) === printUnits(baseline);
    for (const [key, op] of changes) {
      if (history) op.linkedHistory = history;
      storeEdit(key, reset ? null : op);
    }
    rememberWork();
    draw(focus);
  }
  function changeLayout(layout, focus) {
    if (group.contextual) return save(layout, focus);
    const readings = units.map(unit => unit.reading ?? "").join("");
    const key = groupLayouts(layout);
    const exact = [layout, ...choices].find(variant => groupLayouts(variant) === key &&
      variant.map(unit => unit.reading ?? "").join("") === readings);
    if (exact) {
      save(exact, focus);
      return;
    }
    const surfaces = layout.map(unit => unit.surface);
    const allocated = allocateRangeReadings(surfaces, units, doc.split_readings ?? {});
    if (allocated) save(surfaces.map((surface, i) => ({surface, reading: allocated[i]})), focus);
    else notice("現在の読みをこの区切りに割り振れません。");
  }
  function layoutAtCuts(cuts) {
    if (group.loop || (!group.learned && !group.provisional)) {
      const parts = linkedLayoutAtCuts(units, choices, cuts, member.edit?.linkedHistory);
      if (parts) {
        // Preserve the original ruby positions when a merged unit includes plain kana.
        const original = choices.find(layout =>
          cuts.every(cut => splitOffsets(layout).includes(cut)) &&
          layout.map(part => part.reading ?? "").join("") === parts.map(part => part.reading ?? "").join(""));
        if (!original) return parts;
        const merged = mergeAtCuts(original, cuts);
        return merged.every((part, i) => part.reading === parts[i].reading) ? merged : parts;
      }
    }
    const exact = [...layouts.values()].find(layout => String(splitOffsets(layout)) === String(cuts));
    if (exact) return exact;
    const suggested = group.suggestedLayouts.find(({parts, existingCuts}) =>
      existingCuts.every(cut => cuts.includes(cut)) && cuts.every(cut => splitOffsets(parts).includes(cut)));
    return suggested && mergeAtCuts(suggested.parts, cuts);
  }
  function mergeAtCuts(layout, cuts) {
    let cursor = 0;
    const parts = [];
    for (const unit of layout) {
      if (!parts.length || cuts.includes(cursor)) parts.push(unit);
      else parts.push(combineSplitParts(parts.pop(), unit));
      cursor += [...unit.surface].length;
    }
    return parts;
  }
  function marker(cut) {
    const active = currentCuts.includes(cut);
    const proposed = (active ? currentCuts.filter(offset => offset !== cut) : [...currentCuts, cut]).sort((a, b) => a - b);
    const layout = layoutAtCuts(proposed);
    if (!layout && !free) {
      const separator = element("span", "|", "fixed-boundary-separator");
      separator.setAttribute("aria-hidden", "true");
      return separator;
    }
    if (!editing) return element("span", active ? "/" : "=", "tentative-separator");
    const focus = member.key + ":cut:" + cut;
    const label = group.provisional ? "暫定B単位の区切りを切り替え · " + scope : "区切りを切り替え · " + scope;
    const node = button(active ? "/" : "=", () => {
      // A linked layout's visible kana offsets omit the sound of standalone digits.
      if (!group.contextual && /[0-9０-９]/u.test(group.surface)) {
        if (group.provisional && layout) return save(layout, focus);
        const edges = [0, ...proposed, [...group.surface].length];
        const surfaces = edges.slice(1).map((end, i) => [...group.surface].slice(edges[i], end).join(""));
        const history = rememberRangeReadings(units, structuredClone(member.edit?.linkedHistory));
        const result = repartitionDetail(surfaces, units, baseline, history, doc.split_readings ?? {});
        if (!result.ambiguous) return save(result.units, focus, individual, reviewOffsets, history);
        if (history.numbers) return notice("現在の読みをこの区切りに割り振れません。");
      }
      if (layout) return changeLayout(layout, focus);
      const reading = units.map(part => part.reading ?? "").join("");
      const parts = allocateCandidateSplit(free.units[0], proposed, reading, doc.split_readings ?? {});
      if (parts) return save(parts, focus);
      if (confirm("読みを割り振れません。この範囲を詳細処理に送りますか？ · " + scope)) {
        save(units, focus, individual, new Set([...group.surface].map((_, i) => i)));
      }
    }, label);
    node.className = "boundary-join-toggle";
    node.dataset.focus = focus;
    node.setAttribute("aria-label", label);
    node.setAttribute("aria-pressed", String(!active));
    return node;
  }

  const whole = member.units.length === 1 && member.units[0];
  const marked = member.edit?.op === "mark_group";
  const wholeMarked = group.learned && marked;
  const canMark = editing && !group.provisional && (!group.learned || group.contextual);
  const reviewKey = member.key + ":detail";
  const reviewLabel = group.surface + "全体を詳細処理に送る · " + scope;
  function toggleReview() {
    if (!canEdit()) return;
    for (const [key, change] of toggleRepeatedReview(doc, group, member)) storeEdit(key, change);
    rememberWork();
    draw(marked ? member.key + ":ruby:0:0" : reviewKey);
  }
  if (wholeMarked) {
    const range = element("span", undefined, "unit cleared");
    const [start, end] = member.span;
    range.reviewUnit = {start, end, surface: group.surface};
    range.append(renderSourceText(group.surface, start, sentence));
    range.title = group.surface + "の詳細処理を取り消す · " + scope;
    if (canMark) bindMarkButton(range, reviewKey, true, range.title, toggleReview);
    content.append(range);
  } else if (candidateSplit) content.append(renderCandidateSplit(doc, sentence, whole, editing, footnotes));
  let offset = 0;
  for (const [i, part] of wholeMarked || candidateSplit ? [] : units.entries()) {
    const start = member.span[0] + offset;
    const end = start + [...part.surface].length;
    const source = member.units.find(unit => unit.start === start && unit.end === end && unit.reading === part.reading);
    const matching = choices.find(layout => groupLayouts(layout) === groupLayouts(units) && layout[i].reading === part.reading)
      ?? layoutAtCuts(currentCuts);
    const template = matching?.[i]?.reading === part.reading ? matching[i] : undefined;
    const numeric = !group.provisional && digitRun(part.surface) &&
      (member.edit?.linkedHistory?.numbers?.[offset + ":" + (end - member.span[0])] || part.reading);
    const target = Boolean(numeric) || (source?.target ?? template?.target ?? requiresReading(part.surface));
    const reference = group.defaultUnits ?? member.units;
    const preferred = reference.find(unit => unit.start - reference[0].start === offset &&
      unit.end - reference[0].start === end - member.span[0])?.reading;
    const candidates = repeatedReadingCandidates(matching ? [...choices, matching] : choices,
      offset, end - member.span[0], preferred);
    if (numeric) {
      candidates.preferred = null;
      candidates.choices = [{reading: null}, {reading: numeric}];
    }
    const unit = {...source, ...part, start, end, target, choices: candidates.choices,
      ruby: source?.ruby ?? template?.ruby ?? [], changes: source?.changes ?? [], review: source?.review ?? []};
    const markers = alternatives.filter(cut => offset < cut && cut < end - member.span[0] &&
      (group.provisional || group.loop || observed.has(cut) || !insideNamePart(sentence, member.span[0] + cut)))
      .map(cut => ({cut: cut - offset, node: marker(cut)}));
    if (group.provisional) {
      unit.layout = {provisional: member.span[0], cuts: currentCuts};
      const peers = individual ? [member] : group.members.filter(peer => !peer.edit?.individual);
      // A linked choice must be valid at every occurrence.
      if (!currentCuts.length) unit.choices = source.choices.filter(choice => peers.every(peer =>
        peer.units[0].choices.some(option => option.reading === choice.reading)));
      const piece = provisionalPart(unit, part.reading ?? matching?.[i]?.reading);
      content.append(renderUnit(doc, sentence, piece, editing, footnotes, markers,
        indexAt => readingChoice(doc, sentence, piece, indexAt, peers), peers));
      offset = end - member.span[0];
      if (currentCuts.includes(offset)) content.append(marker(offset));
      continue;
    }
    const cycle = orderedReadingChoices({...unit, reading: candidates.preferred});
    const canCycle = cycle.some(reading => reading !== part.reading);
    const key = member.key + ":ruby:" + i;
    const from = start - member.span[0], to = end - member.span[0];
    const cleared = reviewOffsets.has(from);
    const markLabel = group.learned ? reviewLabel : part.surface +
      (cleared ? "の詳細処理を取り消す · " : "を詳細処理に送る · ") + scope;
    function changeReview(on, focus, parts = units) {
      if (group.learned) return toggleReview();
      // Clearing a ruby withdraws the last choice. Keep the original as context for review.
      if (on && target && cycle.length) {
        parts = units.map((piece, j) => i === j ? {...piece, reading: cycle[0]} : piece);
      }
      const next = new Set(reviewOffsets);
      for (let pos = from; pos < to; pos++) {
        if (on) next.add(pos);
        else next.delete(pos);
      }
      save(parts, focus, individual, next);
    }
    function render(boundaries) {
      const node = renderUnit(doc, sentence, unit, editing && target && (canCycle || canMark), footnotes, boundaries,
        indexAt => ({
          key, scope: canMark ? markLabel : scope, cleared, displayed: cleared ? null : part.reading, choices: cycle,
          clear: canMark ? () => changeReview(true, key + ":" + indexAt) : undefined,
          next(options = cycle, focus = key + ":" + indexAt) {
            const next = cleared ? 0 : options.indexOf(part.reading) + 1;
            if (!cleared && canMark && next >= options.length && !options.includes(null)) return changeReview(true, focus);
            const reading = options.length ? options[next % options.length] : part.reading;
            const parts = units.map((piece, j) => i === j ? {...piece, reading} : piece);
            if (cleared) changeReview(false, focus, parts);
            else save(parts, focus);
          },
        }));
      if (canMark && !target) {
        node.title = markLabel;
        bindMarkButton(node, key + ":0", cleared, markLabel, () => changeReview(!cleared, key + ":0"));
      }
      return node;
    }
    content.append(render(markers));
    offset = end - member.span[0];
    if (currentCuts.includes(offset)) content.append(marker(offset));
  }
  if (group.learned && !wholeMarked && editing && layouts.size > 1 && [...layouts.values()].some(layout => {
    const cuts = splitOffsets(layout);
    const union = [...new Set([...cuts, ...currentCuts])].sort((a, b) => a - b);
    const distance = union.filter(cut => cuts.includes(cut) !== currentCuts.includes(cut)).length;
    return distance > 1 && !layoutAtCuts(union);
  })) {
    const select = element("select");
    select.setAttribute("aria-label", "区切りを選ぶ · " + scope);
    for (const [key, layout] of layouts) {
      const option = element("option", layout.map(unit => unit.surface).join(" / "));
      option.value = key;
      select.append(option);
    }
    select.value = groupLayouts(units);
    select.addEventListener("change", () => {
      const next = select.value;
      select.value = groupLayouts(units);
      changeLayout(layouts.get(next));
    });
    box.append(select);
  }
  if (group.learned) return box;
  const numeral = number <= 20 ? String.fromCodePoint(0x2460 + number - 1) : "(" + number + ")";
  const groupLabel = "連動グループ " + number + " · " + group.surface;
  const action = individual ? "連動に戻す" : "この箇所だけ別扱い";
  const label = groupLabel + " · " + action;
  if (editing) {
    const focus = member.key + ":scope";
    const toggle = button(numeral, () => {
      if (!canEdit()) return;
      if (candidateSplit) {
        record(splitKey, null);
        draw(focus);
        return;
      }
      if (!individual) {
        save(units, focus, true);
        return;
      }
      const updated = rejoinRepeated(doc, group, member);
      const own = group.provisional ? provisionalReadings(doc, member) : [];
      const peer = group.provisional && group.members.find(item => !item.edit?.individual);
      const inherited = peer ? provisionalReadings(doc, peer).map(([, edit]) => copyProvisionalReading(edit, member)) : [];
      const difference = own.length || inherited.length ? "読み・区切りと詳細処理の範囲を連動側に合わせます。" :
        marked !== (updated.edit?.op === "mark_group") ?
          (marked ? "この箇所の詳細処理を取り消します。" : "この箇所も詳細処理に送ります。") :
        marked && updated.changed ? "詳細処理の範囲と読み・区切りを連動側に合わせます。" :
        updated.changed ? printUnits(units) + " → " + printUnits(updated.units) : "";
      if (difference && !confirm("この箇所を連動に戻しますか？\n\n" + difference)) return;
      for (const [key] of own) storeEdit(key, null);
      for (const [key, edit] of inherited) storeEdit(key, edit);
      record(member.key, updated.edit);
      draw(focus);
    }, label);
    toggle.dataset.focus = focus;
    toggle.setAttribute("aria-label", groupLabel + " · この箇所だけ別扱い");
    toggle.setAttribute("aria-pressed", String(individual));
    toggle.className = "repeated-group-marker";
    box.append(toggle);
  } else {
    const scopeMarker = element("span", numeral, "repeated-group-marker");
    scopeMarker.title = groupLabel + " · " + scope;
    box.append(scopeMarker);
  }
  return box;
}

function prepareRestoration(doc) {
  if (!doc.skipped || doc.state === "excluded" || reserved(doc.number) || !sessionStore.writable) return;
  const draft = {mode: "archive", docs: [{number: doc.number, revision: doc.revision}]};
  const issue = prepareSubmission(draft, new Set([doc.number]), [{op: "unskip", doc: doc.number}]);
  const session = {...draft, ...issue, id: crypto.randomUUID(), phase: "prepared"};
  if (!writeSessions([...sessions, session])) return;
  renderSavedSessions();
  showPreparedIssue(session, true);
  draw();
}

const firstRendaku = "First review of rendaku";
let expandedRendaku = null;

function rendakuPanel(items) {
  const section = element("article", undefined, "document rendaku-panel show-all");
  section.id = "rendaku-panel";
  const header = element("header", undefined, "toolbar");
  header.append(element("h2", "連濁の確認（" + items.length + "件）"));
  section.append(header);
  for (const [kind, title] of ["清音", "濁音", "半濁音"].entries()) {
    const group = items.filter(item => item.kind === kind);
    if (!group.length) continue;
    section.append(element("h3", title + "（" + group.length + "件）"));
    for (const {doc, sentence, left, unit, control, variants} of group) {
      const id = "rendaku-" + sentence.number + "-" + unit.start;
      const open = expandedRendaku === id;
      const line = element("div", undefined, "rendaku-row");
      line.id = id;
      const chars = [...sentence.text];
      const before = element("span", undefined, "rendaku-before");
      before.append(element("bdi", chars.slice(0, left.start).join("")));
      const after = element("span", chars.slice(unit.end).join(""), "rendaku-after");
      const toggle = element("button", undefined, "rendaku-toggle");
      toggle.type = "button";
      toggle.dataset.focus = id;
      const value = control.displayed;
      toggle.append(left.surface + "｜" + unit.surface + "（");
      if (value) toggle.append(element("strong", hiragana(value[0])), hiragana(value.slice(1)));
      else toggle.append(control.cleared ? "－" : "∅");
      toggle.append("）");
      toggle.classList.toggle("edited", value !== unit.reading);
      toggle.classList.toggle("cleared", control.cleared);
      toggle.title = "タップで読みを切り替え · －で詳細処理へ";
      bindRuby(toggle, {clear: control.clear, next: () => control.next(variants, id)});
      const expand = button(open ? "▴" : "▾", () => {
        expandedRendaku = open ? null : id;
        draw(id + "-expand");
      }, open ? "文を閉じる" : "全文を表示して編集");
      expand.dataset.focus = id + "-expand";
      expand.setAttribute("aria-expanded", String(open));
      line.append(element("small", String(sentence.number)), before, toggle, after, expand);
      section.append(line);
      if (open) {
        const full = renderDocument(doc, null, sentence.number);
        full.id = "expanded-" + full.id;
        prefixExpandedLinks(full);
        section.append(full);
      }
    }
  }
  return section;
}

function prefixExpandedLinks(full) {
  for (const node of full.querySelectorAll("[id]")) node.id = "expanded-" + node.id;
  for (const link of full.querySelectorAll('a[href^="#"]')) link.hash = "#expanded-" + link.hash.slice(1);
  for (const node of full.querySelectorAll("[aria-controls]")) {
    node.setAttribute("aria-controls", "expanded-" + node.getAttribute("aria-controls"));
  }
}

function renderDocument(doc, tray = null, onlySentence = null) {
  const section = element("article", undefined, "document");
  section.id = "document-" + doc.number;
  const header = element("header", undefined, "toolbar");
  const detail = doc.state === "detail";
  const editing = canEdit();
  const title = element("h2", "文書 " + displayNumber(doc.number));
  section.append(header);
  if (doc.state === "excluded") {
    title.append(" · 除外");
    header.append(title);
    section.classList.add("excluded-document");
    section.append(doc.pre_screened
      ? screenedPlaceholder(displayNumber(doc.number))
      : element("p", "この文書は除外されました。", "excluded-placeholder"));
    return section;
  }
  const heading = element("div", undefined, "document-heading");
  const frozen = activeSession?.search?.matches[doc.number];
  const hits = frozen ? new Set(frozen) : showSearch?.get(doc.number);
  const expanded = detail ? showFullDetailDocuments : hits ? showFullSearchDocuments : showAllDocuments;
  const showingAll = expanded.has(doc.number);
  const viewLabel = all => detail ? (all ? "修正対象" : "全部表示") :
    hits ? (all ? "検索結果のみ" : "全文") : (all ? "グローバル設定" : "全部表示");
  function applyView(all) {
    if (detail) section.classList.toggle("show-all", all);
    else if (hits) section.classList.toggle("search-results-only", !all);
    else section.classList.toggle("show-all", all);
  }
  const view = button(viewLabel(showingAll), () => {
    const nextShowAll = !expanded.has(doc.number);
    const bar = header.getBoundingClientRect();
    const anchor = bar.top <= 1 ? [...section.querySelectorAll(".sentence, .excluded-placeholder")]
      .find(row => row.getClientRects().length && row.getBoundingClientRect().bottom > bar.bottom) : undefined;
    const offset = anchor?.getBoundingClientRect().top;
    if (nextShowAll) expanded.add(doc.number);
    else expanded.delete(doc.number);
    applyView(nextShowAll);
    view.textContent = viewLabel(nextShowAll);
    if (activeSession) rememberWork(readingPosition());
    if (anchor?.getClientRects().length) {
      window.scrollBy(0, anchor.getBoundingClientRect().top - offset);
    } else if (bar.top <= 1 && section.getBoundingClientRect().bottom <= bar.height) {
      section.scrollIntoView({block: "start"});
    }
  }, "文書の表示範囲を切り替え");
  view.className = "document-view-toggle";
  if (detail) section.classList.add("detail-document");
  if (hits) section.classList.add("search-result");
  applyView(showingAll);
  heading.append(title, view);
  if (activeSession) heading.append(button("中断", () => $("pause-work").click(), "作業をここで中断"));
  if (mode === "archive") {
    title.append(" · スキップ");
    view.hidden = true;
    const destination = {bulk: "一括処理", detail: "詳細処理", completed: "処理済み"}[doc.state];
    const restore = button("スキップ解除", () => prepareRestoration(doc), destination + "に戻すイシューを準備");
    restore.disabled = Boolean(reserved(doc.number) || !sessionStore.writable);
    header.append(element("small", "解除後は「" + destination + "」に戻ります"), restore);
  } else if (doc.state === "completed" && !activeSession) {
    const start = button("この文書を編集", () => startDocumentWork(doc));
    start.disabled = !sessionStore.writable || Boolean(reserved(doc.number));
    if (start.disabled) start.title = sessionStore.writable ? "別の作業で確保中の文書です。" : "プレビュー専用です。";
    const actions = element("span", undefined, "actions");
    actions.append(start);
    heading.append(actions);
  }
  header.append(heading);
  if (editing) header.append(scopeActions(doc));
  const documentAction = editing ? edits.get(doc.number + ":0:scope")?.op : undefined;
  const documentSkipped = documentAction === "skip" || (doc.skipped && documentAction !== "unskip");
  if (documentSkipped && doc.word_salad_reason) {
    section.append(element("p", "文書スキップ（原文） " + doc.word_salad_reason, "note"));
  }
  const linked = documentSkipped ? new Map() : numberedGroups(doc, edits);
  if (doc.state === "bulk" && !documentSkipped) {
    for (const original of doc.sentences) {
      const action = edits.get(doc.number + ":" + original.number + ":scope")?.op;
      const row = action === "unskip" ? restoredSentence(original) : original;
      if (action === "skip") continue;
      for (const choice of row.learned_boundaries ?? []) {
        if (row.status !== "draft" && !(choice.loop && row.status === "boundary_review")) continue;
        if (choice.loop && [...linked.values()].some(({member}) => member.sentence === row.number &&
            member.span[0] < choice.span[1] && choice.span[0] < member.span[1])) continue;
        const item = learnedBoundaryGroup(doc, row, choice, edits);
        if (item && !item.member.units.some(unit => unit.provisional_b)) linked.set(row.number + ":" + choice.span[0], item);
      }
    }
  }
  for (const original of doc.sentences) {
    if (onlySentence !== null && original.number !== onlySentence) continue;
    const detailTarget = detail && Boolean(original.detail?.length);
    const readOnlyContext = detail && !detailTarget;
    const rowEditing = editing && !readOnlyContext;
    const skipped = original.status.startsWith("skip_");
    const saved = skipped ? original.restorable : null;
    const sentenceAction = rowEditing ? edits.get(doc.number + ":" + original.number + ":scope")?.op : undefined;
    const restoring = skipped && sentenceAction === "unskip";
    const displayed = restoring ? restoredSentence(original) :
      saved ? {...original, ...saved, status: original.status} : original;
    const missingWithoutUnits = !displayed.units?.length && !displayed.status.startsWith("skip_") &&
      firstMissingRuby({...doc, sentences: [displayed]}, []);
    const sourceText = displayed.text ?? "";
    const detailedSearch = new Set(detail ? displayed.detail?.filter(item =>
      item.span && (item.web_search || item.sources?.length)) : []);
    const detailSearchAnchors = new Map([...detailedSearch].map(item => item.span[1]).sort((a, b) => a - b)
      .map(end => [end, null]));
    const sentence = {...displayed, units: unitsForDisplay(doc, displayed), highlightedSpaces: japaneseSpaceOffsets(sourceText),
      readingPoints: readingConventionMatches(sourceText, displayed.units), hiraganaLookalikes: hiraganaLookalikeOffsets(sourceText),
      ...nameDisplay(displayed, index.name_search_ranges?.[displayed.number]), detailSearchAnchors};
    const checks = [];
    if (tray && doc.state === "bulk" && !documentSkipped && documentAction !== "exclude" &&
        (!sentenceAction || restoring) && sentence.status === "draft") {
      sentence.units = sentence.units?.map((unit, i, units) => {
        if (!i || !unit.reading || !unit.changes.includes(firstRendaku)) return unit;
        const group = voiceGroups.find(g => g.includes(unit.reading[0]));
        if (!group) return unit;
        checks.push({doc, sentence, left: units[i - 1], unit, group, kind: group.indexOf(unit.reading[0])});
        return {...unit, changes: unit.changes.filter(reason => reason !== firstRendaku)};
      });
    }
    const annotationStatus = saved?.status ?? sentence.status;
    const tentative = annotationStatus === "boundary_review" && sentence.tentative_boundary;
    const completed = doc.state === "completed";
    const annotationEditing = rowEditing && !sentence.status.startsWith("skip_");
    const editKey = doc.number + ":" + sentence.number + ":line";
    const editingText = rowEditing && editors.has(editKey);
    const replacedText = rowEditing && Boolean(edits.get(editKey)?.units);
    const splitSuggestions = sentence.units?.some(unit => visibleSplits(doc, sentence, unit)
      .some(option => option.kind !== "dictionary_decomposition"));
    const dictionaryJoins = doc.state === "bulk" && sentence.dictionary_joins?.length;
    if (sentence.status === "excluded") {
      const placeholder = sentence.pre_screened
        ? screenedPlaceholder(displayNumber(doc.number), sentence.number)
        : element("p", "この位置の文は除外されました。", "excluded-placeholder");
      if (readOnlyContext) placeholder.classList.add("detail-context");
      section.append(placeholder);
      continue;
    }
    const withdrawnAdditions = new Set((sentence.dictionary ?? []).filter(entry =>
      annotationEditing && readingWithdrawsAddition(doc, sentence, entry)));
    const dictionaryEntries = sentence.dictionary?.filter(entry => !withdrawnAdditions.has(entry) &&
      registrationStillUsed(entry, sentence.units, headwords) &&
      ((!detail && !sentence.status.startsWith("skip_")) || (entry.kind !== "candidate" && entry.kind !== "proposed")));
    const row = element("section", undefined, "sentence");
    if (readOnlyContext) row.classList.add("detail-context");
    row.id = "sentence-" + sentence.number;
    if (hits?.has(sentence.number)) row.classList.add("search-hit");
    if (documentSkipped || sentenceAction === "skip" || sentence.status.startsWith("skip_")) row.classList.add("skipped");
    const line = element("div", undefined, "line");
    const label = element("a", String(sentence.number), "id");
    label.href = "#sentence-" + sentence.number;
    const text = element("p", undefined, "text");
    if (missingWithoutUnits && !replacedText) text.classList.add("missing-ruby");
    if (tentative && (sentence.units || completed)) text.classList.add("boundary-guide");
    const actions = rowEditing ? scopeActions(doc, original) : null;
    actions?.classList.add("controls");
    if (annotationEditing && !detail && (doc.state === "completed" || sentence.status === "boundary_review" || sentence.units?.some(missingRequiredRuby))) {
      const editor = button("⚒", () => openSentenceEditor(doc, sentence, text, editKey), "区切りと読みを編集");
      editor.setAttribute("aria-label", editor.title);
      actions.prepend(editor);
      if (sentence.direct_edits) actions.append(element("small", String(sentence.direct_edits)));
    }
    line.append(label, text);
    if (actions) line.append(actions);
    row.append(line);
    // Rebuild the linked ruby, numbered footnotes and badges together. Keep live editors in place.
    let displayedNotes = [];
    function renderAnnotations(collectRendaku = false) {
      const feedback = document.createDocumentFragment();
      text.replaceChildren();
      const footnotes = [];
      const readingEditing = annotationEditing && !detail && !replacedText;
      text.inert = editingText;
      if (sentence.units && dictionaryJoins) {
        text.append(renderDictionaryBoundaries(doc, sentence, readingEditing, footnotes, linked));
      } else if (sentence.units && tentative && !completed) {
        text.append(renderBoundaryReadings(doc, sentence, readingEditing, footnotes, linked));
      } else if (sentence.units) {
        let repeatEnd = 0;
        for (const unit of sentence.units) {
          if (unit.start < repeatEnd) continue;
          const item = linked.get(sentence.number + ":" + unit.start);
          if (item && !replacedText) {
            repeatEnd = item.member.span[1];
            text.append(renderRepeatedExpression(doc, sentence, item.group, item.member, item.number, footnotes,
              readingEditing));
          } else text.append(renderReadingSplit(doc, sentence, unit, readingEditing, footnotes));
        }
      } else if (tentative) {
        text.append(renderTentativeBoundary(tentative, readingEditing, completed, sentence));
      } else {
        text.append(renderSourceText(sourceText, 0, sentence));
      }
      const dictionary = dictionaryNotes(dictionaryEntries, text, annotationEditing,
        entry => annotationEditing && !replacedText && candidateSplitState(doc, sentence, entry, edits));
      const repeatedPoint = sentence.units?.some(unit => {
        const item = linked.get(sentence.number + ":" + unit.start);
        return item && (item.member.edit || (!item.group.contextual && item.group.layouts.length > 1));
      });
      const markedForDetail = annotationEditing && sentenceAnnotationEdits(doc, sentence)
        .some(([, op]) => isReviewRangeEdit(op.op) || ["split_dictionary_candidate", "split_reading"].includes(op.op));
      const hasReviewPoint = markedForDetail || repeatedPoint || restoring || sentence.unskipped || withdrawnAdditions.size || dictionary?.querySelector(".dictionary-candidate") ||
        splitSuggestions || dictionaryJoins ||
        editingText || replacedText || missingWithoutUnits || sentence.readingPoints.length || sentence.search_evidence?.some(note => !note.rendaku_confirmed && !checks.some(({unit}) =>
          note.rendaku_confirmed === false && note.span[0] === unit.start && note.span[1] === unit.end)) ||
        sentence.hiraganaLookalikes.size ||
        sentence.units?.some(unit => unit.changes.length || unit.review.length || missingRequiredRuby(unit) ||
          dictionaryMismatch(unit, activeDictionaryPairs) || unit.inflection_mismatch || firstReadingCue(doc, sentence, unit) ||
          readingOmissionCue(doc, sentence, unit) || unit.web_evidence ||
          alwaysHighlightReading(unit, sentence.units));
      row.classList.toggle("unchanged", !row.classList.contains("skipped") && !hasReviewPoint &&
        (completed || sentence.status !== "boundary_review") && !sentence.detail?.length);
      if (splitSuggestions && !replacedText && !row.classList.contains("skipped")) {
        footnotes.unshift(...provisionalBFootnotes(sentence, text, doc.state));
      }
      for (const status of new Set([sentence.status, annotationStatus])) {
        if (!notes[status] || (completed && status === "boundary_review")) continue;
        const tentative = status === "boundary_review" && sentence.tentative_boundary;
        const qualifier = tentative?.source_recheck === "ok" ? "（原文の再確認では問題なし・暫定の区切り）" :
          tentative ? "（暫定の区切り）" : "";
        const reason = status === "skip_source" && (sentence.source_skip_note ?? index.source_skip_notes?.[sentence.number]);
        feedback.append(element("p", notes[status] + qualifier + (reason ? " — " + reason : ""), "sentence-note"));
      }
      const replacement = replacedText && edits.get(editKey);
      if (replacement && !firstMissingRuby({...doc, sentences: [sentence]}, [replacement])) {
        for (const warning of text.querySelectorAll(".missing-ruby")) warning.classList.remove("missing-ruby");
      }
      if (text.classList.contains("missing-ruby") || text.querySelector(".missing-ruby")) {
        feedback.append(element("p", "読み未取得 · 読みを入れるか、詳細処理・スキップ・除外を指定してください。", "sentence-note missing-ruby-note"));
      }
      const sharedReadings = [...new Set((sentence.units ?? []).map(unit => unit.repeated_reading).filter(Boolean))];
      if (sharedReadings.length) {
        feedback.append(element("p", "連動グループの読みを割り振れませんでした（" + sharedReadings.join("、") + "）。",
          "sentence-note"));
      }
      for (const {word, start, end, anchor} of sentence.readingPoints) {
        footnotes.push({span: [start, end], anchor, note_ja: `${word}：${readingConventions.get(word)}`});
      }
      for (const item of detailedSearch) {
        footnotes.push({...item, anchor: detailSearchAnchors.get(item.span[1])});
      }
      feedback.append(...renderReadingFootnotes(sentence, text,
        footnotes.concat(knownNameFootnotes(sentence, text), unverifiedNameFootnotes(sentence, text),
          savedSearchFootnotes(sentence, text))));
      if (dictionary) feedback.append(dictionary);
      if (row.id.startsWith("expanded-")) {
        prefixExpandedLinks(text);
        prefixExpandedLinks(feedback);
      }
      for (const note of displayedNotes) note.remove();
      displayedNotes = [...feedback.children];
      line.after(feedback);
      for (const check of checks) {
        const {unit, group} = check;
        const box = [...text.querySelectorAll(".unit")].find(b => b.reviewUnit?.start === unit.start && b.reviewUnit.end === unit.end);
        const control = box?.readingControl;
        if (!control?.clear || !control.choices.includes(unit.reading)) {
          row.classList.remove("unchanged");
          box?.classList.add("stage-change");
          continue;
        }
        if (!collectRendaku) continue;
        const variants = [unit.reading, ...control.choices.filter(r => r && r !== unit.reading &&
          group.includes(r[0]) && r.slice(1) === unit.reading.slice(1))];
        tray.push({...check, control, variants});
      }
    }
    renderAnnotations(true);
    const candidates = dictionaryEntries?.filter(entry => ["candidate", "proposed"].includes(entry.kind));
    const mismatches = sentence.units?.filter(unit => unit.dictionary_mismatch);
    if (candidates?.length || mismatches?.length) dictionaryRefreshers.set(row, previous => {
      if (candidates?.some(entry => alreadyRegistered(entry, previous) !== alreadyRegistered(entry)) ||
          mismatches?.some(unit => dictionaryMismatch(unit, previous) !== dictionaryMismatch(unit, activeDictionaryPairs))) {
        renderAnnotations();
      }
    });
    if (detailTarget) {
      const scope = doc.number + ":" + sentence.number;
      const commenting = Boolean(edits.get(scope + ":review-comment")?.comment);
      const rangeEditors = element("fieldset", undefined, "detail-editors");
      rangeEditors.disabled = commenting;
      const revert = button("元に戻す", () => {
        const {changes, drafts} = detailWork(scope);
        for (const key of changes) edits.delete(key);
        for (const key of drafts) editors.delete(key);
        rememberWork();
        draw();
      });
      const refreshRevert = () => {
        const {changes, drafts} = detailWork(scope);
        revert.disabled = !changes.length && !drafts.length;
      };
      refreshRevert();
      for (const [i, item] of sentence.detail.entries()) {
        const span = item.span ? [...sentence.text].slice(...item.span).join("") : "";
        if (!detailedSearch.has(item)) {
          if (item.sources?.length) row.append(renderReadingSource({...item, mark: span,
            id: "detail-source-" + sentence.number + "-" + i}));
          else {
            const line = element("p", span ? span + " · " : "", "sentence-note");
            appendReadingNote(line, item.note_ja);
            if (item.web_search) line.append("（ウェブ検索あり）");
            row.append(line);
          }
        }
        if (item.pos_review) {
          if (annotationEditing && item.approval_id) {
            const label = element("label");
            const check = element("input");
            check.type = "checkbox";
            check.checked = Boolean(activeSession.acceptPos?.[doc.number]?.includes(item.approval_id));
            check.addEventListener("change", () => {
              if (!canEdit()) return;
              const ids = new Set(activeSession.acceptPos?.[doc.number]);
              if (check.checked) ids.add(item.approval_id); else ids.delete(item.approval_id);
              if (!replaceSession({...activeSession, acceptPos: {...activeSession.acceptPos, [doc.number]: [...ids]}}))
                check.checked = !check.checked;
            });
            label.append(check, span + " をこの品詞・原形で登録（未選択なら見送り）");
            row.append(label);
          }
          continue;
        }
        if (annotationEditing && item.span) rangeEditors.append(detailRangeEditor(doc, sentence, item, refreshRevert));
      }
      if (annotationEditing) {
        if (editors.has(editKey) || edits.get(editKey)?.units) rangeEditors.append(editorView(doc, sentence));
        if (rangeEditors.childElementCount) row.append(rangeEditors);
        if (sentence.detail.some(item => !item.pos_review)) {
          rangeEditors.append(revert);
          row.append(detailComment(doc, sentence));
        }
      }
    } else if (annotationEditing) {
      const ranges = bulkClearedRanges(doc, sentence,
        [...text.querySelectorAll(".unit")].map(node => node.reviewUnit).filter(Boolean));
      if (ranges.childElementCount) row.append(ranges);
    }
    if (editing && !detail && (editors.has(editKey) || edits.get(editKey)?.units)) row.append(editorView(doc, sentence));
    if (onlySentence !== null) return row;
    section.append(row);
  }
  return section;
}

async function draw(focus) {
  const current = ++renderVersion;
  reviewLoaded = false;
  reader.setAttribute("aria-busy", "true");
  const searching = Boolean(showSearch || activeSession?.search);
  reader.classList.toggle("search-active", searching || mode === "archive");
  $("visibility-filters").disabled = searching || mode === "archive";
  $("search-display-note").hidden = !searching;
  const visible = renderIndex();
  rememberPreview();
  renderWorkControls();
  renderSavedSessions();
  renderReturnedIssues();
  if (historyOpen) renderDictionaryHistory();
  else renderDictionaryHistoryTab();
  try {
    const entries = activeSession ? index.documents : activeEntries();
    const chosen = (searching || mode === "archive") && !activeSession ? visible : entries.filter(entry => selected.has(entry.number));
    const loaded = await Promise.all(chosen.map(entry => loadDoc(entry.number)));
    if (current !== renderVersion) return;
    const session = activeSession;
    const stale = session ? staleDocuments(session, index) : [];
    if (stale.length) {
      const previous = new Map();
      await Promise.all(session.docs.filter(doc => stale.includes(doc.number)).map(async doc => {
        const cached = documents.get(doc.number + ":" + doc.revision);
        if (cached) previous.set(doc.number, await cached.catch(() => undefined));
      }));
      if (current !== renderVersion || activeSession?.id !== session.id) return;
      const kept = replaySession(activeSession, index, loaded, previous);
      if (!replaceSession(kept)) return;
      notice();
      storedEdits(kept);
      selected.clear();
      for (const {number} of kept.docs) selected.add(number);
      return await draw(focus);
    }
    renderedDocuments = new Map(loaded.map(doc => [doc.number, doc]));
    selectedDictionaryVotes = queue === "detail" ? new Map() : dictionaryVotes(votingDocuments(loaded, edits));
    if (activeSession && mode === "in-progress" && queue !== "detail" && !activeSession.dictionaryDecisions && canEdit()) {
      replaceSession({...activeSession, dictionaryDecisions: freezeDictionaryVotes(selectedDictionaryVotes, activeSession.docs)});
    }
    const tray = canEdit() && mode === "in-progress" && queue === "bulk" ? [] : null;
    const sections = loaded.map(doc => renderDocument(doc, tray));
    if (tray?.length) sections.push(rendakuPanel(tray));
    reader.replaceChildren(...sections);
    reviewLoaded = true;
    $("status").textContent = chosen.length ? chosen.length + " 文書を表示中" :
      searching ? "一致する文書はありません。" :
      activeEntries().length ? "文書番号を選択してください。" : "表示できる文書はありません。";
    if (edits.size) $("status").textContent += " · 未提出 " + edits.size + " 件";
    if (focus) {
      const selector = '[data-focus="' + CSS.escape(focus) + '"]';
      const target = reader.querySelector("#rendaku-panel " + selector) ?? reader.querySelector(selector);
      target?.focus({preventScroll: true});
    }
  } catch (error) {
    if (current === renderVersion) {
      reader.replaceChildren();
      $("status").textContent = error.message;
    }
  } finally {
    if (current === renderVersion) {
      reader.setAttribute("aria-busy", "false");
      renderWorkControls();
    }
  }
}

function cancelSearch() {
  clearTimeout(searchTimer);
  $("search-feedback").textContent = "";
  return ++searchVersion;
}

function resetSearch() {
  cancelSearch();
  composingQuery = false;
  showSearch = null;
  searchQuery = "";
  searchPage = 0;
  showFullSearchDocuments.clear();
  $("query").value = "";
}

function updateMode(next, name = queue) {
  if (mode !== next || queue !== name) selectionStartEdited = false;
  mode = next;
  queue = name;
  resetSearch();
  $("queues").hidden = mode !== "in-progress";
  $("archive").setAttribute("aria-pressed", mode === "archive");
  $("document-work-controls").hidden = mode === "archive" || historyOpen;
  $("search").hidden = mode !== "completed";
  for (const node of document.querySelectorAll("[data-queue]")) node.setAttribute("aria-pressed", node.dataset.queue === queue);
  $("in-progress").setAttribute("aria-pressed", mode === "in-progress");
  $("completed").setAttribute("aria-pressed", mode === "completed");
}

function changeMode(next, name = queue) {
  if (historyOpen) setHistoryOpen(false);
  if (next === mode && name === queue) return;
  navigateSelection(() => {
    updateMode(next, name);
    selected.clear();
    draw();
  });
}

function navigateSelection(action) {
  if (!activeSession) {
    notice();
    action();
    return;
  }
  pendingNavigation = action;
  const dialog = $("change-selection");
  dialog.returnValue = "keep";
  dialog.showModal();
}

function startWork() {
  if (!reviewLoaded || $("start-work").disabled || activeSession) return;
  beginWork(activeEntries().filter(doc => selected.has(doc.number) && doc.state !== "excluded"));
}

function startDocumentWork(doc) {
  if (!reviewLoaded || activeSession || !sessionStore?.writable) return;
  if (showSearch) {
    startSearchWork(doc.number);
    return;
  }
  beginWork([doc], {returnPreview: {selected: [...selected]}});
}

function startSearchWork(number) {
  if (!showSearch || !reviewLoaded || activeSession || !sessionStore?.writable) return;
  const scope = searchPageEntries().filter(doc => number === undefined || doc.number === number);
  const matches = Object.fromEntries(scope.map(doc => [doc.number, [...showSearch.get(doc.number)]]));
  const sentenceIds = matches[number] ?? [];
  const visibleMatch = sentenceIds.find(id => {
    const rect = $("sentence-" + id)?.getBoundingClientRect();
    return rect && rect.bottom > 0 && rect.top < innerHeight;
  });
  beginWork(scope, {search: {query: searchQuery, matches}, focusSentence: visibleMatch ?? sentenceIds[0]});
}

async function beginWork(entries, {search, focusSentence, returnPreview} = {}) {
  if (entries.some(doc => reserved(doc.number))) return;
  const docs = entries.map(({number, revision}) => ({number, revision}));
  if (!docs.length) return;
  const session = {id: crypto.randomUUID(), phase: "active", mode, queue, docs, edits: [], editors: []};
  if (search) session.search = search;
  session.position = readingPosition(session);
  if (returnPreview) session.returnPreview = returnPreview;
  if (mode === "in-progress" && queue !== "detail") session.dictionaryDecisions = freezeDictionaryVotes(selectedDictionaryVotes, docs);
  if (!writeSessions([...sessions, session])) return;
  cancelSearch();
  composingQuery = false;
  $("query").value = searchQuery;
  notice();
  selected.clear();
  for (const doc of docs) selected.add(doc.number);
  if (search) showFullSearchDocuments.clear();
  await draw();
  if (activeSession?.id !== session.id) return;
  if (focusSentence !== undefined) $("sentence-" + focusSentence)?.scrollIntoView({block: "nearest"});
  else if (returnPreview) $("document-" + docs[0].number)?.scrollIntoView({block: "start"});
  else return;
  rememberWork();
}

function restoreReviewSelection(session) {
  selected.clear();
  if (session.returnPreview) {
    const previous = new Set(session.returnPreview.selected);
    for (const doc of activeEntries()) if (previous.has(doc.number)) selected.add(doc.number);
  } else if (session.search && mode === "completed") {
    $("query").value = searchQuery;
    const previous = new Set(preferences.selected ?? []);
    for (const doc of activeEntries()) if (previous.has(doc.number)) selected.add(doc.number);
  }
}

function leaveWork(phase) {
  if (!activeSession) return false;
  const session = activeSession;
  const next = phase === "paused" ? sessions.map(session => session.id === activeSession.id
    ? {...session, phase, position: readingPosition(), edits: [...edits], editors: [...editors]} : session)
    : sessions.filter(session => session.id !== activeSession.id);
  if (!writeSessions(next)) return false;
  storedEdits();
  restoreReviewSelection(session);
  notice();
  return true;
}

async function showActiveWork() {
  updateMode(activeSession.mode, activeSession.queue);
  if (activeSession.search) $("query").value = activeSession.search.query;
  const position = activeSession.position;
  if (position?.filters) {
    for (const id of visibilityControls) $(id).checked = position.filters[id];
    settings();
    const expanded = expandedFor(activeSession);
    for (const {number} of activeSession.docs) expanded.delete(number);
    for (const number of position.expanded) expanded.add(number);
  }
  const id = activeSession.id;
  selected.clear();
  for (const doc of activeSession.docs) selected.add(doc.number);
  storedEdits(activeSession);
  notice();
  await draw();
  if (position && activeSession?.id === id && reviewLoaded) restoreReadingPosition(position);
}

const returnedLabels = {
  reading: "読みの変更", clear: "読みの取り消し", mark_kana: "詳細処理へ", mark_number: "詳細処理へ", mark_symbol: "詳細処理へ", mark_group: "連動表現を詳細処理へ",
  skip: "スキップ", unskip: "スキップ解除", exclude: "除外", replace_units: "文の編集",
  replace_range: "範囲の編集", resolve_boundary: "区切りの選択", join_dictionary_boundaries: "辞書の区切りを結合",
  split_reading: "読みの分割", keep_kana_boundary: "区切りを維持", review_comment: "コメント", revert: "元に戻す",
  split_dictionary_candidate: "辞書候補の分割",
  approve_bulk: "一括処理の確認", approve_details: "詳細処理の確認",
};
const returnedReasons = {
  "submitted revision unavailable": "提出時点の文書を比較できませんでした。",
  "document unavailable": "文書を利用できません。",
  "document metadata changed": "文書の処理状態または設定が変わりました。",
  "sentence selection changed": "文の構成が変わりました。",
  "dictionary candidates changed": "辞書候補が変わりました。",
  "provisional B review changed": "B単位の確認箇所が変わりました。",
  "document-wide edit overlaps changes": "文書全体の操作と更新が重なりました。",
  "sentence unavailable": "対象の文を利用できません。",
  "edited sentence changed": "編集した文が更新されました。",
};
const issuePage = (number, base = index.issue_url) => new URL(String(number), base).href;
let returnViewVersion = 0;

function returnReason(item) {
  const match = item.reason.match(/sentence (\d+):/);
  const reason = returnedReasons[item.reason.split(": ").at(-1)] ?? item.reason;
  return (match ? "文 " + match[1] + " · " : "") + reason;
}

function returnEditorButton(submission, receipt, item) {
  const number = item.doc;
  const node = button("文書 " + displayNumber(number) + " を編集", () =>
    navigateSelection(() => openReturn(submission, receipt, undefined, number)), returnReason(item));
  node.className = "primary";
  const entry = index.documents.find(doc => doc.number === number);
  const held = submissionReservation(sessions, index, number);
  node.disabled = !sessionStore?.writable || !entry || entry.state === "excluded" || Boolean(held);
  if (held) node.title = held.id === activeSession?.id ? "編集中です。" : "保存した作業を確認してください。";
  return node;
}

function renderReturnedIssues() {
  const items = Object.entries(index.submission_receipts ?? {}).filter(([, receipt]) =>
    receipt.status === "returned" && receipt.returned?.some(item => !item.child));
  $("returned-issues").hidden = !items.length;
  $("returned-list").replaceChildren(...items.flatMap(([submission, receipt]) => {
    const {reviewable, waiting} = returnedReviewState(submission, receipt, sessions);
    const rows = [];
    if (reviewable.length) {
      const row = element("li", undefined, "toolbar");
      const link = element("a", "#" + receipt.issue + " 元のイシュー");
      link.href = issuePage(receipt.issue);
      link.target = "_blank";
      link.rel = "noopener noreferrer";
      row.append(element("span", "取り込み済み " + receipt.applied.length + "文書 · 差し戻し " + reviewable.length + "文書"),
        ...reviewable.map(item => returnEditorButton(submission, receipt, item)),
        button("差し戻しを確認", () => openReturn(submission, receipt)), link);
      rows.push(row);
    }
    for (const {session, documents} of waiting) {
      const row = element("li", undefined, "toolbar returned-awaiting");
      const search = new URL("../issues", index.issue_url);
      search.searchParams.set("q", 'is:issue "' + session.payload.submission + '"');
      const link = element("a", "GitHub で再提出を探す");
      link.href = search.href;
      link.target = "_blank";
      link.rel = "noopener noreferrer";
      const undo = button("未提出に戻す", () => undoSubmitted(session.id));
      undo.disabled = !sessionStore.writable;
      const scope = selectionDescription(documents.map(number => ({number})));
      row.append(element("span", "#" + receipt.issue + " · 文書 " + scope + " · 提出済み · 取り込み待ち"), link, undo);
      rows.push(row);
    }
    return rows;
  }));
}

function returnProposal(op, row) {
  const span = op.span && row?.text && [...row.text].slice(...op.span).join("");
  const detail = op.marks && row?.text ? op.marks.map(range => [...row.text].slice(...range).join("")).join(" / ")
    : op.units ? printUnits(op.units) : op.op === "reading"
    ? [span, op.prior, "→", op.reading].filter(Boolean).join(" ")
    : op.comment ?? (op.op === "resolve_boundary" ? (op.join ? "結合" : "分割") : span);
  return (returnedLabels[op.op] ?? op.op) + (detail ? " · " + detail : "");
}

async function openReturn(submission, receipt, draft = sessions.find(session =>
  session.phase === "prepared" && !session.reviewDraft && session.payload?.return_of === submission), editNumber) {
  const version = ++returnViewVersion;
  const panel = $("returned-review");
  panel.dataset.submission = submission;
  panel.hidden = false;
  panel.replaceChildren(element("p", "イシュー #" + receipt.issue + " を読み込み中です。"));
  try {
    const githubPath = new URL(issuePage(receipt.issue)).pathname;
    const response = await fetch("https://api.github.com/repos" + githubPath, {cache: "no-store"});
    if (!response.ok) throw new Error("GitHubからイシューを読み込めませんでした。");
    const {body} = await response.json();
    if (version === returnViewVersion) await showReturn(submission, receipt, body, version, draft, editNumber);
  } catch (error) {
    if (version !== returnViewVersion) return;
    const pasted = element("textarea");
    pasted.setAttribute("aria-label", "元のイシュー本文");
    pasted.rows = 5;
    const link = element("a", "GitHubで元のイシューを開く");
    link.href = issuePage(receipt.issue);
    link.target = "_blank";
    link.rel = "noopener noreferrer";
    const status = element("p", error.message);
    panel.replaceChildren(status, link, element("p", "イシュー本文をコピーして貼り付けてください。"), pasted,
      button("読み込む", async () => {
        try { await showReturn(submission, receipt, pasted.value, version, draft, editNumber); }
        catch (error) { status.textContent = error.message; }
      }));
  }
}

async function showReturn(submission, receipt, body, version, draft, editNumber) {
  const checksum = new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(body)));
  if (Array.from(checksum, value => value.toString(16).padStart(2, "0")).join("") !== receipt.body_digest) {
    throw new Error("元のイシュー本文が取り込み時と一致しません。");
  }
  const original = JSON.parse(body.match(/^\s*```json\s+([\s\S]*?)\s*```\s*$/)?.[1] ?? "null");
  if (original?.submission !== submission) throw new Error("提出IDが一致しません。");
  const latest = await fetchIndex();
  if (version !== returnViewVersion) return;
  const current = latest.submission_receipts?.[submission];
  if (JSON.stringify(current) !== JSON.stringify(receipt)) throw new Error("差し戻しが更新されました。一覧から開き直してください。");
  if (!activeSession) index = latest;
  renderReturnedIssues();
  const {reviewable: pending} = returnedReviewState(submission, receipt, sessions);
  if (editNumber !== undefined) {
    const panel = $("returned-review");
    const item = pending.find(entry => entry.doc === editNumber);
    const doc = item && await loadDoc(editNumber);
    if (version !== returnViewVersion) return;
    if (!doc || !sessionStore.writable || activeSession || reserved(editNumber) ||
        doc.revision !== index.documents.find(entry => entry.number === editNumber)?.revision) {
      panel.textContent = "この文書は現在編集できません。保存した作業と最新の差し戻しを確認してください。";
      return;
    }
    const session = returnedSession(original, item, doc);
    session.returnReason = returnReason(item);
    session.restoredCount = session.edits.length + session.boundaryJoins.length;
    if (!writeSessions([...sessions, session])) return;
    panel.hidden = true;
    clearPreparedIssue();
    setHistoryOpen(false);
    if (doc.state !== "detail") showAllDocuments.add(editNumber);
    await showActiveWork();
    if (activeSession?.id === session.id) $("document-work-controls").scrollIntoView({block: "start"});
    return;
  }
  const snapshots = await Promise.all(pending.map(async item => {
    const entry = latest.documents.find(doc => doc.number === item.doc);
    const doc = entry && entry.state !== "excluded" ? await loadDoc(item.doc, entry.revision) : null;
    return {item, doc, operations: original.operations.map((op, i) => ({op, i})).filter(({op}) => op.doc === item.doc)};
  }));
  if (version !== returnViewVersion) return;

  const panel = $("returned-review");
  const controls = snapshots.map(({item, doc, operations}) => {
    const saved = draft?.returnDraft?.[item.doc];
    const restore = saved && (saved.action === "drop" || saved.revision === doc?.revision) ? saved : undefined;
    const group = element("fieldset");
    group.append(element("legend", "文書 " + displayNumber(item.doc)));
    group.append(element("p", returnReason(item)));
    if (doc) group.append(returnEditorButton(submission, receipt, item));
    const action = element("select");
    for (const [value, text] of [["", "処理を選ぶ"], ["apply", "修正して再提出"], ["drop", "最新版を維持して解決"]]) {
      const option = element("option", text);
      option.value = value;
      if (value === "apply" && !doc) option.disabled = true;
      action.append(option);
    }
    action.setAttribute("aria-label", "文書 " + displayNumber(item.doc) + " の処理");
    if (restore) action.value = restore.action;
    else if (saved?.action) group.append(element("p", "文書が更新されました。再提出する編集を確認してください。"));
    group.append(action);
    const bySentence = Map.groupBy ? Map.groupBy(operations, ({op}) => op.sentence) :
      operations.reduce((map, entry) => map.set(entry.op.sentence, [...(map.get(entry.op.sentence) ?? []), entry]), new Map());
    const rows = [], conflicts = [];
    for (const [sentence, list] of bySentence) {
      const row = doc?.sentences.find(row => row.number === sentence && row.status !== "excluded");
      const safe = doc?.revision === item.revision && list.every(({i, op}) =>
        item.replay.includes(i) && !op.private_comment && !op.override_ranges);
      const box = element("div", undefined, "return-operation");
      box.append(element("strong", (sentence === undefined ? "文書全体" : "文 " + sentence) +
        (safe ? " · 適用可能" : " · 要確認")));
      if (row?.text) {
        box.append(element("p", row.text));
        if (row.units?.length) box.append(element("p", "現在 · " + printUnits(row.units)));
      }
      for (const {op} of list) box.append(element("p", "提出 · " + returnProposal(op, row)));
      if (safe) {
        rows.push(() => list.map(({op}) => op));
      } else {
        const choice = element("select");
        const options = [["", "解決方法を選ぶ"], ["keep", "現在の状態を維持"]];
        const span = doc?.state === "detail" && row?.detail?.length === 1 ? row.detail[0].span : null;
        const surface = span ? [...row.text].slice(...span).join("") : row?.text;
        const currentUnits = span ? row.units?.filter(unit => unit.start >= span[0] && unit.end <= span[1]) : row?.units;
        if (surface && (doc.state !== "detail" || span) && !row.status.startsWith("skip_")) {
          options.push(["reading", "現在の区切りと読みを修正"]);
        }
        if (doc) options.push(["edit", "操作を編集（JSON）"]);
        for (const [value, text] of options) {
          const option = element("option", text);
          option.value = value;
          choice.append(option);
        }
        choice.setAttribute("aria-label", "競合の解決方法");
        const editor = element("textarea");
        editor.hidden = true;
        editor.rows = 4;
        editor.setAttribute("aria-label", "再提出する編集内容");
        const prior = restore?.conflicts?.[sentence];
        const drafts = {...prior?.drafts};
        let previousChoice;
        choice.addEventListener("change", () => {
          if (previousChoice) drafts[previousChoice] = editor.value;
          previousChoice = choice.value;
          editor.hidden = !["reading", "edit"].includes(choice.value);
          editor.value = drafts[choice.value] ?? (choice.value === "reading"
            ? printUnits(surfaceText(currentUnits ?? []) === surface ? currentUnits : [{surface}])
            : JSON.stringify(list.map(({op}) => op), null, 2));
        });
        if (prior?.choice) {
          choice.value = prior.choice;
          choice.dispatchEvent(new Event("change"));
        }
        conflicts.push(() => [sentence, {choice: choice.value, drafts: {...drafts, [choice.value]: editor.value}}]);
        box.append(choice, editor);
        rows.push(() => {
          if (choice.value === "keep") return [];
          if (choice.value === "reading") {
            const units = parseUnits(editor.value);
            if (surfaceText(units) !== surface) throw new Error("文 " + sentence + " の表記が原文と一致しません。");
            return [span ? {op: "replace_range", doc: item.doc, sentence, span, units}
              : {op: "replace_units", doc: item.doc, sentence, units}];
          }
          if (choice.value === "edit") {
            const edited = JSON.parse(editor.value);
            if (!Array.isArray(edited) || edited.some(op => op?.doc !== item.doc || op.sentence !== sentence)) {
              throw new Error("編集した操作の文書番号と文番号を確認してください。");
            }
            return edited;
          }
          throw new Error("文書 " + displayNumber(item.doc) + " の競合の解決方法を選んでください。");
        });
      }
      group.append(box);
    }
    return {item, doc, group, action, rows, conflicts};
  });

  const status = element("p");
  status.setAttribute("role", "alert");
  const prepare = button("差し戻し分のイシューを準備", async () => {
    prepare.disabled = true;
    try {
      if (!sessionStore?.writable) throw new Error("このタブはプレビュー専用です。");
      const latest = await fetchIndex();
      if (JSON.stringify(latest.submission_receipts?.[submission]) !== JSON.stringify(receipt)) {
        throw new Error("差し戻しが更新されました。一覧から開き直してください。");
      }
      const saved = sessions.find(session => session.id === draft?.id && session.phase === "prepared");
      const operations = [], docs = [], dropped = [];
      for (const {item, doc, action, rows} of controls) {
        if (!action.value) continue;
        if (submissionReservation(sessions, latest, item.doc, saved?.id)) {
          throw new Error("文書 " + displayNumber(item.doc) + " は別の作業で確保中です。");
        }
        if (action.value === "drop") {
          dropped.push(item.doc);
          continue;
        }
        if (latest.documents.find(entry => entry.number === item.doc)?.revision !== doc.revision) {
          throw new Error("文書 " + displayNumber(item.doc) + " が更新されました。一覧から開き直してください。");
        }
        const edits = rows.flatMap(get => get());
        if (!edits.length) throw new Error("再提出する編集がありません。「最新版を維持して解決」を選べます。");
        operations.push(...edits);
        docs.push({number: item.doc, revision: doc.revision});
      }
      if (!docs.length && !dropped.length) throw new Error("処理する文書を選んでください。");
      const payload = {format: original.format, submission: saved?.payload.submission ?? crypto.randomUUID(), return_of: submission,
        revisions: Object.fromEntries(docs.map(item => [item.number, item.revision])), operations};
      if (dropped.length) payload.drop_returned = dropped;
      if (original.dictionary_review && docs.length) payload.dictionary_review = original.dictionary_review;
      if (saved && JSON.stringify(saved.payload) !== JSON.stringify(payload)) payload.submission = crypto.randomUUID();
      await checkRequiredRuby(payload);
      const returnDraft = Object.fromEntries(controls.map(({item, doc, action, conflicts}) => [
        item.doc, {action: action.value, revision: doc?.revision, conflicts: Object.fromEntries(conflicts.map(save => save()))}
      ]));
      const session = {id: saved?.id ?? crypto.randomUUID(), phase: "prepared", payload, privateNotes: {}, docs,
        edits: [], editors: [], returnDraft};
      if (!(saved ? replaceSession(session) : writeSessions([...sessions, session]))) return;
      index = latest;
      panel.hidden = true;
      await draw();
      showPreparedIssue(session, true);
    } catch (error) { status.textContent = error.message; }
    finally { prepare.disabled = false; }
  });
  panel.replaceChildren(element("h3", "イシュー #" + receipt.issue),
    element("p", "処理を選んだ文書だけを再提出します。辞書候補は、再提出した文書で確認できる判断を引き継ぎます。"),
    ...controls.map(({group}) => group), status, prepare, button("閉じる", () => { panel.hidden = true; }));
}

async function fetchIndex() {
  const response = await fetch("index.json", {cache: "no-cache"});
  if (!response.ok) throw new Error("文書一覧を読み込めませんでした。");
  latestRevisions = await response.json();
  headwords = registeredHeadwords(latestRevisions.dictionary_history ?? []);
  const previous = activeDictionaryPairs;
  activeDictionaryPairs = new Set((latestRevisions.dictionary_history ?? [])
    .filter(entry => !entry.disabled && entry.events?.some(({action}) => action === "registered" || action === "enabled"))
    .map(entry => registrationKey(entry.surface, entry.reading)));
  if (previous.size !== activeDictionaryPairs.size || [...previous].some(key => !activeDictionaryPairs.has(key))) {
    for (const row of reader.querySelectorAll(".sentence")) dictionaryRefreshers.get(row)?.(previous);
  }
  return latestRevisions;
}

function clearPreparedIssue() {
  preparedId = undefined;
  $("payload-box").hidden = true;
  $("payload").value = "";
  if (notesURL) URL.revokeObjectURL(notesURL);
  notesURL = undefined;
  $("private-notes").removeAttribute("href");
  $("issue-link").removeAttribute("href");
}

function applySubmissionReceipts(receipts = index.submission_receipts) {
  if (!sessionStore?.writable) return false;
  const next = reconcileSubmissions(sessions, receipts);
  return next !== sessions && writeSessions(next);
}

async function refreshSubmissions() {
  if (refreshingSubmissions || document.hidden || !index) return;
  refreshingSubmissions = true;
  try {
    const latest = await fetchIndex();
    const dictionaryFields = ["dictionary_history", "dictionary_pending", "dictionary_declines", "dictionary_notices_read",
      "dictionary_history_read"];
    const dictionaryChanged = dictionaryFields
      .some(key => JSON.stringify(index[key]) !== JSON.stringify(latest[key]));
    if (renderRevisionNotice() || activeSession) {
      const receiptsChanged = JSON.stringify(index.submission_receipts) !== JSON.stringify(latest.submission_receipts);
      index = {...index, submission_receipts: latest.submission_receipts,
        ...Object.fromEntries(dictionaryFields.map(key => [key, latest[key]]))};
      const reconciled = applySubmissionReceipts(latest.submission_receipts);
      if (reconciled) renderSavedSessions();
      if (receiptsChanged) {
        renderReturnedIssues();
        if (activeSession?.returnOf) renderWorkControls();
      }
      if (dictionaryChanged || reconciled) {
        if (historyOpen) renderDictionaryHistory();
        else renderDictionaryHistoryTab();
      }
      return;
    }
    if (!dictionaryChanged && JSON.stringify(index.submission_receipts) === JSON.stringify(latest.submission_receipts) &&
        !sessions.some(session => session.phase === "submitted" &&
          latest.submission_receipts?.[session.payload.submission])) return;
    index = latest;
    applySubmissionReceipts();
    await draw();
  } catch {
    // A failed fetch leaves the lock in place until a receipt can be loaded.
  } finally {
    refreshingSubmissions = false;
  }
}

async function undoSubmitted(id) {
  if (!sessionStore?.writable) return;
  await refreshSubmissions();
  const session = sessions.find(item => item.id === id && item.phase === "submitted");
  if (!session || !confirm("GitHubで未提出の場合に使ってください。編集とイシュー本文を保存したまま、未提出に戻しますか？")) return;
  if (replaceSession({...session, phase: "prepared"})) {
    notice();
    await draw();
  }
}

async function resumeWork(id) {
  try {
    index = await fetchIndex();
    if (activeSession) return;
    const session = sessions.find(item => item.id === id && item.phase === "paused");
    if (session && replaceSession({...session, phase: "active"})) {
      setHistoryOpen(false);
      await showActiveWork();
    }
  } catch (error) { notice(error.message); }
}

function discardSavedWork(session) {
  const name = session.payload?.format === historyIssueFormat ? "辞書登録履歴" : "文書 " + selectionDescription(session.docs);
  if (!confirm(name + " の保存した作業を破棄しますか？")) return;
  removeSavedWork(session);
}

function removeSavedWork(session) {
  if (!writeSessions(sessions.filter(item => item.id !== session.id))) return false;
  if (preparedId === session.id) clearPreparedIssue();
  notice();
  draw();
  return true;
}

async function reopenPreparedIssue(id, {retry = false} = {}) {
  try {
    index = await fetchIndex();
    let session = sessions.find(item => item.id === id);
    if (!session || !["prepared", "rejected"].includes(session.phase)) return;
    if (retry && session.phase === "rejected" && !staleIssue(session)) {
      const overlap = session.docs.some(({number}) => activeSession?.docs.some(doc => doc.number === number) ||
        reserved(number));
      if (overlap) throw new Error("対象文書は別の作業で確保されています。");
      const {receipt, ...saved} = session;
      const retried = {...saved, phase: "prepared", payload: {...saved.payload, submission: crypto.randomUUID()}};
      if (!replaceSession(retried)) return;
      session = retried;
    }
    await draw();
    showPreparedIssue(session);
  } catch (error) { notice(error.message); }
}

async function checkRequiredRuby(payload) {
  const docs = await Promise.all(Object.keys(payload.revisions ?? {}).map(number => loadDoc(Number(number))));
  for (const doc of docs) {
    const missing = firstMissingRuby(doc, payload.operations);
    if (!missing) continue;
    $("sentence-" + missing.sentence)?.scrollIntoView({block: "center"});
    throw new Error("読み未取得 · 文書 " + displayNumber(doc.number) + "・文 " + missing.sentence + "「" +
      missing.surface + "」。読みを入れるか、詳細処理・スキップ・除外を指定してください。");
  }
}

async function prepareIssue(event) {
  if (issuePreparing || !reviewLoaded || !canEdit()) return;
  const fromBottom = event.currentTarget.id === "submit-bottom";
  let session = activeSession;
  issuePreparing = true;
  notice();
  renderWorkControls();
  try {
    const latest = await fetchIndex();
    if (activeSession?.id !== session.id) return;
    if (renderRevisionNotice()) {
      $("revision-notice").scrollIntoView({block: "nearest"});
      return;
    }
    index = latest;
    if (!pendingReturn(session, index)) throw new Error("この差し戻しはすでに処理されています。");
    if (!canEdit()) {
      await draw();
      if (!canEdit() || activeSession?.id !== session.id || !activeSession.docs.length ||
          (mode === "completed" && !edits.size)) return;
      session = activeSession;
    }
    const chosen = new Set(session.docs.map(doc => doc.number));
    const submitted = session.mode === "in-progress" ? await Promise.all([...chosen].map(number => loadDoc(number))) : [];
    if (!canEdit() || activeSession?.id !== session.id) return;
    for (const doc of submitted) {
      const scopeOp = edits.get(doc.number + ":0:scope")?.op;
      if (doc.state !== "bulk" || ["skip", "exclude"].includes(scopeOp) || (doc.skipped && scopeOp !== "unskip")) continue;
      for (const original of doc.sentences) {
        const scope = doc.number + ":" + original.number;
        const action = edits.get(scope + ":scope")?.op;
        const row = action === "unskip" ? restoredSentence(original) : original;
        if (["skip", "exclude"].includes(action) || row.status.startsWith("skip_")) continue;
        if (row.units?.some(unit => readingSplits(unit, doc.state).some(option => option.required &&
            edits.get(scope + ":" + unit.start + ":split")?.choice !== option.choice))) {
          throw new Error("文書 " + displayNumber(doc.number) + "・文 " + row.number + " の「?」を「=」か「/」にしてください。");
        }
      }
    }
    const unfinished = [...editors.keys()].filter(key => {
      if (editors.get(key).historyOnly) return false;
      const [doc, sentence] = key.split(":");
      return chosen.has(Number(doc)) && !edits.has(doc + ":" + sentence + ":review-comment");
    });
    if (unfinished.length) {
      throw new Error(unfinished.some(key => key.endsWith(":review-range"))
        ? "提出する文書で、範囲の読みを確認してください。"
        : "提出する文書の編集中の欄を確定するか、キャンセルしてください。");
    }
    const bulk = votingDocuments(submitted.filter(doc => doc.state === "bulk"), edits);
    const candidateKeys = new Set(bulk.flatMap(doc => doc.sentences.flatMap(row =>
      (row.dictionary ?? []).filter(entry => entry.kind === "proposed" && !alreadyRegistered(entry)).map(dictionaryKey))));
    const operations = [], layoutReadings = [], dictionaryJoins = new Map();
    const candidateSplits = [...edits.values()].filter(op => op.op === "split_dictionary_candidate");
    const overlapsCandidateSplit = op => candidateSplits.some(split => split.doc === op.doc && split.sentence === op.sentence &&
      split.span[0] < op.span[1] && op.span[0] < split.span[1]);
    const replacements = new Map([...edits.values()].filter(op => op.op === "replace_units")
      .map(op => [op.doc + ":" + op.sentence, []]));
    for (const {replayBase, ...op} of edits.values()) {
      const required = replacements.get(op.doc + ":" + op.sentence);
      if (!required || !["split_reading", "keep_kana_boundary"].includes(op.op)) continue;
      const doc = renderedDocuments.get(op.doc);
      const row = doc?.sentences.find(row => row.number === op.sentence);
      const activeRow = row?.status.startsWith("skip_") ? restoredSentence(row) : row;
      if (activeRow && resolvesRequiredBoundary(op, requiredBoundaryChoices(doc, activeRow))) required.push(op);
    }
    for (const {layout, replayBase, ...op} of edits.values()) {
      const scope = op.doc + ":" + op.sentence;
      if ((layout || ["split_reading", "split_dictionary_candidate", "keep_kana_boundary", "join_dictionary_boundaries"].includes(op.op) ||
          op.group || op.provisional_b || op.learned_boundary) &&
          (edits.get(op.doc + ":0:scope")?.op === "skip" || edits.get(scope + ":scope")?.op === "skip")) continue;
      if ((op.group || op.provisional_b || op.learned_boundary) && overlapsCandidateSplit(op)) continue;
      if (isAnnotationEdit(op) && replacements.has(scope)) {
        if (op.op === "replace_units") operations.push(...replacements.get(scope), op);
        continue;
      }
      if (op.op === "join_dictionary_boundaries") {
        if (!dictionaryJoins.has(scope)) dictionaryJoins.set(scope, {...op, cuts: []});
        dictionaryJoins.get(scope).cuts.push(...op.cuts);
      } else if (layout) {
        const split = edits.get(scope + ":" + layout.split + ":split");
        const selectedJoin = cut => edits.has(dictionaryJoinKey(scope, cut));
        const provisional = edits.get(scope + ":" + layout.provisional + ":provisional-b");
        const active = layout.provisional !== undefined ?
          String(splitOffsets(provisional?.units ?? [])) === String(layout.cuts) :
          layout.rule ? Boolean(activeSession.boundaryJoins?.includes(layout.rule)) === layout.join :
          layout.dictionary ? layout.dictionary.every(selectedJoin) && !op.span.some(selectedJoin) :
            split?.op !== "split_dictionary_candidate" &&
              (split?.choice ?? null) === layout.choice && String(split?.cuts ?? "") === String(layout.cuts ?? "");
        if (active) layoutReadings.push(op);
      } else if (!((op.op === "reading" || isReviewRangeEdit(op.op)) && (edits.has(scope + ":" + op.span[0] + ":split") ||
          op.span.some(cut => edits.has(dictionaryJoinKey(scope, cut)))))) {
        operations.push(op);
      }
    }
    for (const doc of submitted) {
      if (doc.state !== "bulk" || edits.get(doc.number + ":0:scope")?.op === "skip") continue;
      for (const original of doc.sentences) {
        const action = edits.get(doc.number + ":" + original.number + ":scope")?.op;
        const row = action === "unskip" && original.status.startsWith("skip_") ? restoredSentence(original) : original;
        if (row.status !== "boundary_review" || !row.tentative_boundary?.joins?.length ||
            action === "skip" ||
            edits.has(doc.number + ":" + row.number + ":line")) continue;
        const rules = new Set(row.tentative_boundary.joins.map(choice => choice.rule));
        for (const rule of rules) operations.push({
          op: "resolve_boundary", doc: doc.number, sentence: row.number, rule,
          join: Boolean(activeSession.boundaryJoins?.includes(rule))
        });
      }
    }
    for (const doc of bulk) {
      if (edits.get(doc.number + ":0:scope")?.op === "skip") continue;
      for (const entry of doc.repeated_expressions ?? []) {
        const group = repeatedGroup(doc, entry, edits);
        operations.push(...repeatedDefaults(doc, group)
          .filter(op => !replacements.has(op.doc + ":" + op.sentence) && !overlapsCandidateSplit(op)));
      }
    }
    operations.push(...dictionaryJoins.values(), ...layoutReadings);
    const votes = dictionaryVotes(bulk, (doc, row, entry) => {
      const documentAction = edits.get(doc.number + ":0:scope")?.op;
      const sentenceAction = edits.get(doc.number + ":" + row.number + ":scope")?.op;
      return !["skip", "exclude"].includes(documentAction) && !["skip", "exclude"].includes(sentenceAction) &&
        candidateSplitState(doc, row, entry, edits) !== "withdraw" && !readingWithdrawsAddition(doc, row, entry) && !alreadyRegistered(entry);
    });
    const submission = prepareSubmission(session, chosen, operations, candidateKeys, votes);
    await checkRequiredRuby(submission.payload);
    if (session.unapplied?.length && !confirm("前回の編集で復元できなかったものが" + session.unapplied.length +
        "件あります。現在の編集内容で再提出しますか？")) return;
    const reviewDraft = {...activeSession, position: readingPosition(), edits: [...edits], editors: [...editors]};
    const prepared = {...session, id: crypto.randomUUID(), phase: "prepared", ...submission,
                      docs: session.docs.filter(doc => Object.hasOwn(submission.payload.revisions, doc.number)),
                      edits: [], editors: [], reviewDraft};
    const next = sessions.filter(item => item.id !== session.id);
    if (!writeSessions([...next, prepared])) return;
    storedEdits();
    restoreReviewSelection(session);
    draw();
    showPreparedIssue(prepared, true);
    if (fromBottom) $("payload-box").scrollIntoView({block: "start"});
  } catch (error) {
    notice(error.message);
  } finally {
    issuePreparing = false;
    renderWorkControls();
  }
}

async function copyIssueText() {
  try {
    await navigator.clipboard.writeText($("payload").value);
    notice("イシュー本文をコピーしました。");
  } catch {
    $("payload").focus();
    $("payload").select();
  }
}

function showPreparedIssue(session, open = false) {
  preparedId = session.id;
  renderWorkControls();
  const {payload, privateNotes} = session;
  if (notesURL) URL.revokeObjectURL(notesURL);
  $("private-notes").hidden = !Object.keys(privateNotes).length;
  if (!$("private-notes").hidden) {
    notesURL = URL.createObjectURL(new Blob([JSON.stringify({submission: payload.submission, notes: privateNotes})],
      {type: "application/json"}));
    $("private-notes").href = notesURL;
  }
  const history = payload.format === historyIssueFormat;
  const parentIssue = index.submission_receipts?.[payload.return_of]?.issue;
  const title = history ? (payload.dictionary_actions.length ? "辞書登録履歴の更新" :
    payload.dictionary_notices_read?.length ? "辞書登録通知の確認" : "辞書登録履歴の既読更新")
    : session.mode === "archive" ? "スキップ解除 · 文書 " + selectionDescription(session.docs)
    : parentIssue ? "差し戻しの再提出 · #" + parentIssue
    : "読みコーパスの修正 · 文書 " + selectionDescription(session.docs);
  const url = index.issue_url + "?" + new URLSearchParams({title});
  $("payload").value = "```json\n" + JSON.stringify(payload, null, 2) + "\n```";
  $("payload-box").hidden = false;
  $("payload-box").open = true;
  const stale = staleIssue(session);
  $("issue-link").href = url;
  $("issue-link").hidden = stale || session.phase !== "prepared";
  $("issue-submitted").hidden = session.phase !== "prepared";
  if (session.receipt?.reason) notice(session.receipt.reason);
  if (stale) {
    const message = history ? "辞書の状態が更新されました。保存した本文を確認できます。" :
      "文書 " + staleDocuments(session, index).map(displayNumber).join("、") + " が更新されました。保存した本文を確認できます。";
    if (historyOpen) $("dictionary-history-status").textContent = message;
    else notice(message);
  } else if (open && session.phase === "prepared") {
    openIssueTab(session, url);
    copyIssueText();
  }
}

function trackIssueVisit(visit) {
  issueVisit = visit;
  try {
    if (visit) sessionStorage.setItem(issueVisitKey, JSON.stringify(visit));
    else sessionStorage.removeItem(issueVisitKey);
  } catch {}
}

function openIssueTab(session, url) {
  trackIssueVisit({id: session.id, away: false});
  window.open(url, "_blank", "noopener");
}

function issueTabLeft() {
  if (issueVisit && !issueVisit.away) trackIssueVisit({...issueVisit, away: true});
}

function issueTabReturned() {
  if (document.hidden || !document.hasFocus() || !issueVisit?.away ||
      document.querySelector("dialog[open]")) return;
  const session = sessions.find(item => item.id === issueVisit.id && item.phase === "prepared");
  trackIssueVisit(undefined);
  if (session) {
    showPreparedIssue(session);
    showSubmissionResult();
  }
}

function currentPreparedIssue() {
  return sessions.find(item => item.id === preparedId && item.phase === "prepared");
}

function submissionScope(session) {
  if (session.mode === "archive") return "スキップ解除 · 文書 " + selectionDescription(session.docs);
  const parent = session.returnOf ?? session.payload?.return_of;
  if (parent) {
    const issue = index.submission_receipts?.[parent]?.issue;
    const docs = returnedScope(session).map(number => ({number}));
    return "差し戻しの再提出" + (issue ? " · #" + issue : "") + " · 文書 " + selectionDescription(docs);
  }
  return session.payload?.format === historyIssueFormat ? "辞書登録履歴" : "文書 " + selectionDescription(session.docs);
}

function showSubmissionResult() {
  const session = currentPreparedIssue();
  if (!session || $("submission-result").open) return;
  if (issueVisit?.id === session.id) trackIssueVisit(undefined);
  $("submission-scope").textContent = submissionScope(session);
  $("submission-error").hidden = true;
  $("submission-result").showModal();
}

async function returnToEditing() {
  const session = currentPreparedIssue();
  if (!session) return;
  if (session.mode === "archive") {
    if (!writeSessions(sessions.filter(item => item.id !== session.id))) return;
    $("submission-result").close();
    clearPreparedIssue();
    await draw();
    return;
  }
  if (session.payload.return_of && !session.reviewDraft) {
    try {
      index = await fetchIndex();
      const parent = session.payload.return_of;
      const receipt = index.submission_receipts?.[parent];
      if (!receipt || !returnedReviewState(parent, receipt, sessions).reviewable.length) {
        throw new Error("この差し戻しはすでに処理されています。");
      }
      $("submission-result").close();
      clearPreparedIssue();
      await openReturn(parent, receipt, session);
    } catch (error) {
      $("submission-error").textContent = error.message;
      $("submission-error").hidden = false;
    }
    return;
  }
  const historyActions = session.payload.dictionary_actions;
  const draft = session.reviewDraft;
  let error;
  if (draft && (activeSession || draft.docs.some(({number}) =>
    submissionReservation(sessions, index, number, session.id)))) {
    error = "別の作業で文書を使用中です。その作業を終えてから戻ってください。";
  } else if ((historyActions || draft) && !writeSessions(sessions.flatMap(item =>
      item.id === session.id ? (draft ? [draft] : []) : [item]))) {
    error = $("session-notice").textContent;
  }
  if (error) {
    $("submission-error").textContent = error;
    $("submission-error").hidden = false;
    return;
  }
  $("submission-result").close();
  if (draft) {
    clearPreparedIssue();
    setHistoryOpen(false);
    await showActiveWork();
  } else if (historyActions) {
    const pending = new Map([...historyActions, ...(preferences.dictionaryDraft ?? [])]
      .map(action => [action.id, action]));
    savePreferences({dictionaryDraft: [...pending.values()]});
    clearPreparedIssue();
    setHistoryOpen(true);
    renderSavedSessions();
  } else {
    notice("以前の下書きのため、イシュー本文のみ保存されています。");
  }
}

const searchShardCache = new Map();

function loadSearchShard(path) {
  if (!searchShardCache.has(path)) {
    const request = fetch(path, {cache: "force-cache"}).then(response => {
      if (!response.ok) throw new Error("検索データを読み込めませんでした。ページを再読み込みしてください。");
      return response.json();
    }).catch(error => {
      searchShardCache.delete(path);
      throw error;
    });
    searchShardCache.set(path, request);
  }
  return searchShardCache.get(path);
}

async function searchCompleted(query, {restore = false, version = cancelSearch()} = {}) {
  const feedback = $("search-feedback");
  try {
    const {layer, matches} = indexedSearch(query);
    feedback.textContent = "検索中です。";
    const hits = new Map();
    const currentSearch = () => version === searchVersion && !activeSession;
    const paths = index.search_shards?.[layer];
    if (paths) {
      for (let i = 0; i < paths.length; i += 12) {
        const shards = await Promise.all(paths.slice(i, i + 12).map(loadSearchShard));
        if (!currentSearch()) return;
        for (const shard of shards) {
          for (const [number, sentences] of shard) {
            const ids = new Set(sentences.filter(([, value]) => matches(value)).map(([id]) => id));
            if (ids.size) hits.set(number, ids);
          }
        }
      }
    } else {
      const matchSentence = searchMatcher(query);
      const entries = index.documents.filter(doc => doc.state === "completed" && !doc.skipped);
      for (let i = 0; i < entries.length; i += 12) {
        const batch = await Promise.all(entries.slice(i, i + 12).map(doc => loadDoc(doc.number)));
        if (!currentSearch()) return;
        for (const doc of batch) {
          const ids = new Set(doc.sentences.filter(matchSentence).map(sentence => sentence.number));
          if (ids.size) hits.set(doc.number, ids);
        }
      }
    }
    showSearch = hits;
    searchQuery = query;
    showFullSearchDocuments.clear();
    searchPage = 0;
    feedback.textContent = "";
    draw();
  } catch (error) {
    if (version !== searchVersion) return;
    feedback.textContent = error.message;
    if (restore) draw();
  }
}

function scheduleSearch(immediate = false) {
  if (composingQuery || activeSession || mode !== "completed") return;
  const query = $("query").value;
  if (!query.trim()) {
    resetSearch();
    draw();
    return;
  }
  const version = cancelSearch();
  if (query === searchQuery) return;
  if (immediate) searchCompleted(query, {version});
  else searchTimer = setTimeout(() => searchCompleted(query, {version}), 200);
}

function restorePreview() {
  updateMode(["completed", "archive"].includes(preferences.mode) ? preferences.mode : "in-progress",
    preferences.queue === "detail" ? "detail" : "bulk");
  const savedSelection = new Set(Array.isArray(preferences.selected) ? preferences.selected : []);
  for (const doc of activeEntries()) if (savedSelection.has(doc.number)) selected.add(doc.number);
  if (mode === "completed" && typeof preferences.searchQuery === "string" && preferences.searchQuery) {
    $("query").value = preferences.searchQuery;
    searchCompleted(preferences.searchQuery, {restore: true});
  } else {
    draw();
  }
}

function configure() {
  let stored;
  try { stored = JSON.parse(localStorage.getItem(escapedKey + "-display")); } catch { stored = null; }
  for (const status of ["skipped", "excluded"]) {
    const previous = stored?.["show-" + status];
    if (stored?.["hide-" + status] === undefined && typeof previous === "boolean") {
      stored["hide-" + status] = !previous;
    }
  }
  for (const id of controls) {
    const node = $(id);
    if (stored?.[id] !== undefined) {
      if (node.type === "checkbox") node.checked = stored[id];
      else node.value = stored[id];
    }
    node.addEventListener("input", () => {
      settings();
      if (activeSession && visibilityControls.includes(id)) rememberWork(readingPosition());
      if (id === "hide-excluded") draw();
    });
  }
  settings();
  $("display").open = preferences.displayOpen === true;
  $("display").addEventListener("toggle", () => savePreferences({displayOpen: $("display").open}));
  if (Number.isInteger(preferences.nextCount) && preferences.nextCount >= 1 && preferences.nextCount <= 100) {
    $("next-count").value = preferences.nextCount;
  }
  function nextCount() {
    return Math.min(100, Math.max(1, Math.trunc(Number($("next-count").value)) || 1));
  }
  function updateSelectionCount() {
    const limit = nextCount();
    $("select-from-button").textContent = limit + " 件選択";
    return limit;
  }
  function useSelectionCount() {
    const limit = updateSelectionCount();
    $("next-count").value = limit;
    savePreferences({nextCount: limit});
    return limit;
  }
  updateSelectionCount();
  $("next-count").addEventListener("input", () => {
    const limit = updateSelectionCount();
    if ($("next-count").validity.valid && $("next-count").value) savePreferences({nextCount: limit});
  });
  $("selection-start").addEventListener("input", event => {
    selectionStartEdited = Boolean(event.target.value);
  });
  $("in-progress").addEventListener("click", () => changeMode("in-progress"));
  $("completed").addEventListener("click", () => changeMode("completed"));
  $("archive").addEventListener("click", () => changeMode("archive"));
  $("dictionary-history-tab").addEventListener("click", () => setHistoryOpen(true));
  $("dictionary-unread-jump").addEventListener("click", jumpToUnreadDictionary);
  $("dictionary-issue").addEventListener("click", prepareDictionaryIssue);
  for (const node of document.querySelectorAll("[data-queue]")) node.addEventListener("click", () => changeMode("in-progress", node.dataset.queue));
  $("select-next").addEventListener("click", () => {
    const limit = useSelectionCount();
    navigateSelection(() => {
      for (const doc of selectableEntries().filter(doc => !selected.has(doc.number)).slice(0, limit)) selected.add(doc.number);
      draw();
    });
  });
  $("select-from").addEventListener("submit", event => {
    event.preventDefault();
    const start = $("selection-start").valueAsNumber;
    const limit = useSelectionCount();
    navigateSelection(() => {
      const range = selectableEntries().filter(doc => (doc.display_number ?? doc.number) >= start).slice(0, limit);
      if (!range.length) {
        notice("文書 " + start + " 以降に選択できる文書はありません。");
        return;
      }
      selected.clear();
      for (const doc of range) selected.add(doc.number);
      draw();
    });
  });
  $("clear-selection").addEventListener("click", () => navigateSelection(() => { selected.clear(); draw(); }));
  $("jump").addEventListener("submit", async event => {
    event.preventDefault();
    const requested = Number($("document-number").value);
    const entries = pickerEntries();
    const position = entries.findIndex(doc => (doc.display_number ?? doc.number) === requested);
    if (position < 0) { $("status").textContent = "この一覧に文書 " + requested + " はありません。"; return; }
    const {number} = entries[position];
    if (activeSession?.search) {
      $("document-" + number)?.scrollIntoView();
      return;
    }
    if (showSearch) {
      searchPage = Math.floor(position / perPage);
      await draw();
      $("document-" + number)?.scrollIntoView();
      return;
    }
    if (reserved(number)?.phase === "submitted") {
      notice("この文書はイシューの取り込み待ちです。");
      return;
    }
    if (activeSession && selected.has(number)) {
      $("document-" + number)?.scrollIntoView();
      return;
    }
    navigateSelection(async () => {
      selected.add(number);
      await draw();
      const list = $("numbers");
      const target = list.children[position];
      if (target && list.classList.contains("scrollable-numbers")) {
        const bounds = list.getBoundingClientRect();
        const item = target.getBoundingClientRect();
        if (item.top < bounds.top || item.bottom > bounds.bottom) {
          list.scrollTop += item.top - bounds.top;
        }
      }
      $("document-" + number)?.scrollIntoView();
    });
  });
  function turnPage(delta) {
    if (!showSearch) return;
    searchPage += delta;
    draw();
  }
  $("numbers").addEventListener("scroll", event => {
    const list = event.currentTarget;
    if (!list.classList.contains("scrollable-numbers")) return;
    completedScrollTop = list.scrollTop;
    clearTimeout(completedScrollTimer);
    completedScrollTimer = setTimeout(() => savePreferences({completedScrollTop}), 150);
  }, {passive: true});
  $("prev-page").addEventListener("click", () => turnPage(-1));
  $("next-page").addEventListener("click", () => turnPage(1));
  $("start-work").addEventListener("click", startWork);
  $("start-search-work").addEventListener("click", () => startSearchWork());
  $("pause-work").addEventListener("click", () => { if (leaveWork("paused")) draw(); });
  $("discard-work").addEventListener("click", () => {
    if (confirm("現在の作業を破棄しますか？") && leaveWork("discarded")) draw();
  });
  $("change-selection").addEventListener("close", event => {
    const action = pendingNavigation;
    pendingNavigation = undefined;
    const choice = event.target.returnValue;
    if (choice === "pause" && leaveWork("paused") || choice === "discard" && leaveWork("discarded")) action?.();
  });
  for (const id of ["submit", "submit-bottom"]) $(id).addEventListener("click", prepareIssue);
  $("reload-revision").addEventListener("click", () => {
    if (rememberWork(readingPosition())) window.location.reload();
  });
  $("copy-payload").addEventListener("click", copyIssueText);
  $("issue-link").addEventListener("click", () => {
    const session = currentPreparedIssue();
    if (session && !staleIssue(session)) trackIssueVisit({id: session.id, away: false});
  });
  // A suspended tab can scroll or reflow before the next paint. Keep the
  // last visible sentence stable, unless the reviewer has already moved on.
  let suspended;
  function saveForBackground() {
    clearTimeout(positionTimer);
    if (suspended || !activeSession || !reviewLoaded || historyOpen) return;
    const position = readingPosition();
    suspended = {id: activeSession.id, position};
    rememberWork(position);
  }
  function restoreAfterBackground() {
    const saved = suspended;
    if (!saved || document.hidden) return;
    requestAnimationFrame(() => requestAnimationFrame(() => {
      if (suspended !== saved || document.hidden) return;
      suspended = undefined;
      if (saved.id === activeSession?.id && reviewLoaded && !historyOpen && saved.position.anchor) {
        restoreReadingPosition(saved.position);
      }
    }));
  }
  for (const event of ["pointerdown", "touchstart", "wheel", "keydown"]) {
    window.addEventListener(event, () => { suspended = undefined; }, {capture: true, passive: true});
  }
  window.addEventListener("pageshow", restoreAfterBackground);
  window.addEventListener("blur", issueTabLeft);
  window.addEventListener("focus", () => {
    issueTabReturned();
    refreshSubmissions();
  });
  document.addEventListener("visibilitychange", () => {
    if (document.hidden) {
      saveForBackground();
      issueTabLeft();
    } else {
      restoreAfterBackground();
      issueTabReturned();
      refreshSubmissions();
    }
  });
  document.addEventListener("close", issueTabReturned, true);
  setInterval(refreshSubmissions, 60000);
  $("issue-submitted").addEventListener("click", showSubmissionResult);
  $("confirm-unsubmitted").addEventListener("click", returnToEditing);
  $("confirm-submitted").addEventListener("click", () => {
    const session = currentPreparedIssue();
    if (!session) return;
    const docs = session.docs.filter(doc => Object.hasOwn(session.payload.revisions ?? {}, doc.number));
    if (!replaceSession({...session, docs, phase: "submitted"})) {
      $("submission-error").textContent = $("session-notice").textContent;
      $("submission-error").hidden = false;
      return;
    }
    const returned = $("returned-review");
    if (session.payload.return_of && returned.dataset.submission === session.payload.return_of) {
      returnViewVersion++;
      returned.hidden = true;
    }
    clearPreparedIssue();
    $("submission-result").close();
    applySubmissionReceipts();
    draw();
    refreshSubmissions();
  });
  const query = $("query");
  $("reset-search").addEventListener("click", () => {
    query.value = "";
    scheduleSearch(true);
  });
  query.addEventListener("compositionstart", () => {
    composingQuery = true;
    cancelSearch();
  });
  query.addEventListener("compositionend", () => {
    composingQuery = false;
    scheduleSearch();
  });
  query.addEventListener("input", event => {
    if (!event.isComposing) scheduleSearch();
  });
  $("search").addEventListener("submit", event => {
    event.preventDefault();
    scheduleSearch(true);
  });
  window.addEventListener("scroll", () => {
    clearTimeout(positionTimer);
    const id = activeSession?.id;
    if (id && !historyOpen && !document.hidden && !suspended) positionTimer = setTimeout(() => {
      if (activeSession?.id === id && reviewLoaded && !historyOpen && !document.hidden && !suspended) {
        rememberWork(readingPosition());
      }
    }, 250);
  }, {passive: true});
  window.addEventListener("pagehide", () => {
    clearTimeout(completedScrollTimer);
    savePreferences({completedScrollTop});
    saveForBackground();
  });
}

try {
  index = await fetchIndex();
  try {
    sessionStore = await openSessionStore(next => {
      sessions = next;
      sessionStore.writable = false;
      activeSession = undefined;
      storedEdits();
      draw();
    });
  } catch {
    sessionStore = {sessions: [], writable: false};
  }
  sessions = sessionStore.sessions;
  if (sessionStore.writable) activeSession = sessions.find(session => session.phase === "active");
  try { preferences = JSON.parse(localStorage.getItem(previewKey)) ?? {}; } catch {}
  completedScrollTop = Math.max(0, Number(preferences.completedScrollTop) || 0);
  if (sessionStore.writable) {
    try { issueVisit = JSON.parse(sessionStorage.getItem(issueVisitKey)); } catch {}
    applySubmissionReceipts();
  }
  configure();
  issueTabReturned();
  if (activeSession) showActiveWork();
  else restorePreview();
  if (preferences.dictionaryHistoryOpen === true) setHistoryOpen(true);
} catch (error) { $("status").textContent = error.message; }
