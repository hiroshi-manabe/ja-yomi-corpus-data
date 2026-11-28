import {hiragana, katakana, matches, parseUnits, printUnits, splitReading, surfaceText, validReading} from "./syntax.js";

const $ = id => document.getElementById(id);
const reader = $("reader");
const controls = ["size", "font", "scale", "spaces", "highlight", "changed"];
const notes = {
  skip_alphabet: "スキップ（英字など）",
  skip_source: "スキップ（原文）",
  boundary_review: "区切りの確認が必要",
};
const voiceGroups = "カガ キギ クグ ケゲ コゴ サザ シジ スズ セゼ ソゾ タダ チヂ ツヅ テデ トド ハバパ ヒビピ フブプ ヘベペ ホボポ".split(" ");
const escapedKey = "ja-yomi-review-v1";
const perPage = 40;
let mode = "in-progress", queue = "bulk", page = 0, renderVersion = 0;
let showSearch = null, index, notesURL;
const selected = new Set(), documents = new Map(), edits = new Map(), editors = new Map();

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

function groupText(text) {
  const fragment = document.createDocumentFragment();
  for (const part of text.match(/[\p{Script=Hiragana}\p{Script=Katakana}ー]+|[^\p{Script=Hiragana}\p{Script=Katakana}ー]+/gu) || []) {
    fragment.append(element("span", part, /^[\p{Script=Hiragana}\p{Script=Katakana}ー]/u.test(part) ? "kana" : "nonkana"));
  }
  return fragment;
}

function activeEntries() {
  const state = mode === "completed" ? "completed" : queue;
  const active = index.documents.filter(doc => doc.state === state || (state === "bulk" && doc.state === "excluded"));
  return showSearch ? active.filter(doc => showSearch.has(doc.number)) : active;
}

function loadDoc(number) {
  if (!documents.has(number)) {
    const request = fetch("documents/" + number + ".json").then(response => {
      if (!response.ok) throw new Error("文書 " + number + " を読み込めませんでした。");
      return response.json();
    }).catch(error => {
      documents.delete(number);
      throw error;
    });
    documents.set(number, request);
  }
  return documents.get(number);
}

function settings() {
  const values = {};
  for (const id of controls) {
    const node = $(id);
    values[id] = node.type === "checkbox" ? node.checked : node.value;
  }
  localStorage.setItem(escapedKey + "-display", JSON.stringify(values));
  reader.dataset.font = values.font;
  reader.style.setProperty("--body-size", values.size + "px");
  reader.style.setProperty("--nonkana", values.scale);
  reader.classList.toggle("spaces", values.spaces);
  reader.classList.toggle("highlight", values.highlight);
}

function renderIndex() {
  const entries = activeEntries(), paged = mode === "completed";
  const pages = Math.max(1, Math.ceil(entries.length / perPage));
  page = Math.min(page, pages - 1);
  const visible = paged ? entries.slice(page * perPage, (page + 1) * perPage) : entries;
  $("numbers").replaceChildren(...visible.map(doc => {
    const node = button(String(doc.number), () => {
      if (selected.has(doc.number)) selected.delete(doc.number);
      else selected.add(doc.number);
      draw();
    }, "文書 " + doc.number + " · " + (doc.state === "excluded" ? "除外済み" : doc.count + " 文"));
    if (doc.state === "excluded") node.classList.add("excluded-number");
    node.setAttribute("aria-pressed", selected.has(doc.number));
    return node;
  }));
  $("pagination").hidden = !paged || pages < 2;
  $("page-number").textContent = (page + 1) + " / " + pages;
  $("prev-page").disabled = page === 0;
  $("next-page").disabled = page >= pages - 1;
  $("selection-count").textContent = selected.size + " 件選択";
  $("bulk-count").textContent = index.documents.filter(doc => doc.state === "bulk").length;
  $("detail-count").textContent = index.documents.filter(doc => doc.state === "detail").length;
}

function record(key, change) {
  if (change) edits.set(key, change);
  else edits.delete(key);
  $("submit").disabled = !edits.size && (mode === "completed" || !activeEntries().some(
    doc => doc.state !== "excluded" && selected.has(doc.number)));
}

function readingChoice(doc, sentence, unit, indexAt) {
  const key = doc.number + ":" + sentence.number + ":" + unit.start;
  const existing = edits.get(key);
  const displayed = existing?.op === "clear" ? null : existing?.reading ?? unit.reading;
  const choices = unit.choices.map(choice => choice.reading);
  function change(reading) {
    if (reading !== null && reading === unit.reading) record(key, null);
    else record(key, {op: reading === null ? "clear" : "reading", doc: doc.number, sentence: sentence.number,
      span: [unit.start, unit.end], prior: unit.reading, reading});
    draw(key + ":" + indexAt);
  }
  return {key, displayed, choices, clear: () => change(null), next: () => {
    if (choices.length) {
      const current = choices.indexOf(displayed);
      change(current + 1 >= choices.length ? null : choices[current + 1]);
    } else if (existing?.op === "clear") {
      record(key, null);
      draw(key + ":" + indexAt);
    } else change(null);
  }};
}

function bindRuby(node, control) {
  let timeout, long = false;
  function stop() { clearTimeout(timeout); }
  node.addEventListener("pointerdown", event => {
    if (event.button !== 0) return;
    long = false;
    timeout = setTimeout(() => { long = true; control.clear(); }, 520);
  });
  for (const event of ["pointerup", "pointercancel", "pointerleave"]) node.addEventListener(event, stop);
  node.addEventListener("click", () => { if (!long) control.next(); });
  node.addEventListener("keydown", event => {
    if (["Enter", " ", "Delete", "Backspace"].includes(event.key)) {
      event.preventDefault();
      if (["Delete", "Backspace"].includes(event.key)) control.clear();
      else control.next();
    }
  });
}

function renderUnit(doc, sentence, unit) {
  const box = element("span", undefined, "unit");
  const chars = [...unit.surface];
  if (unit.changes.length) {
    box.classList.add("stage-change");
    box.title = unit.changes.join(" / ") + " · " + unit.start + "–" + unit.end;
  }
  if (unit.review.length) box.classList.add("reading-review");
  if (!unit.target) {
    box.append(groupText(unit.surface));
    return box;
  }
  const control = readingChoice(doc, sentence, unit, 0);
  const current = unit.choices.find(choice => choice.reading === control.displayed);
  const bases = current?.ruby?.length ? current.ruby : control.displayed === unit.reading ? unit.ruby : [];
  const pieces = bases.length ? bases : [[0, chars.length, control.displayed]];
  const pair = control.choices.some(kana => kana !== control.displayed && control.displayed &&
    kana.slice(1) === control.displayed.slice(1) &&
    voiceGroups.some(group => group.includes(kana[0]) && group.includes(control.displayed[0])));
  let end = 0;
  for (const [i, [start, stop, reading]] of pieces.entries()) {
    box.append(groupText(chars.slice(end, start).join("")));
    const ruby = element("ruby", undefined, "ruby-control");
    ruby.append(groupText(chars.slice(start, stop).join("")));
    const rt = element("rt");
    if (reading && pair && start === 0) rt.append(element("span", hiragana(reading[0]), "voicing"), hiragana(reading.slice(1)));
    else rt.textContent = reading ? hiragana(reading) : "―";
    ruby.append(rt);
    ruby.setAttribute("role", "button");
    ruby.tabIndex = 0;
    ruby.dataset.focus = control.key + ":" + i;
    const position = 1 + control.choices.indexOf(control.displayed);
    const description = chars.slice(start, stop).join("") + "・" +
      (control.displayed ? hiragana(control.displayed) + " " + position + "/" + control.choices.length : "読みなし");
    ruby.title = description + (box.title ? " · " + box.title : "") + " · クリックで変更、長押しで消去";
    ruby.setAttribute("aria-label", ruby.title);
    if (edits.has(control.key)) ruby.classList.add(control.displayed ? "edited" : "cleared");
    bindRuby(ruby, readingChoice(doc, sentence, unit, i));
    box.append(ruby);
    end = stop;
  }
  box.append(groupText(chars.slice(end).join("")));
  return box;
}

function scopeActions(doc, sentence = null) {
  const box = element("div", undefined, "actions");
  const scope = doc.number + ":" + (sentence?.number || 0) + ":scope";
  const existing = edits.get(scope)?.op;
  const data = {doc: doc.number, ...(sentence ? {sentence: sentence.number} : {})};
  for (const [label, op] of [["スキップ", "skip"], ["除外", "exclude"]]) {
    box.append(button(existing === op ? label + "を取消" : label, () => {
      if (existing !== op && op === "exclude" &&
          !confirm((sentence ? "この文" : "この文書全体") + "を除外対象にしますか？ 提出後に確定した除外は元に戻せません。")) return;
      record(scope, existing === op ? null : {op, ...data});
      draw();
    }));
  }
  if (sentence?.status.startsWith("skip_") || doc.skipped) {
    box.append(button("スキップ解除", () => {
      record(scope, existing === "unskip" ? null : {op: "unskip", ...data});
      draw();
    }));
  }
  return box;
}

function editorView(doc, sentence, detail) {
  const key = doc.number + ":" + sentence.number + ":line";
  const state = editors.get(key);
  const saved = edits.get(key);
  const box = element("div", undefined, "editor");
  if (!state) {
    if (saved?.units) box.append(element("output", printUnits(saved.units)));
    return box;
  }
  const field = element("textarea");
  field.rows = 3;
  field.value = state.value;
  field.setAttribute("aria-label", "表記と読み");
  field.addEventListener("input", () => { state.value = field.value; });
  const warning = element("p", undefined, "warning");
  warning.setAttribute("role", "alert");
  const comment = element("input");
  comment.placeholder = detail ? "モデルへのコメント" : "読みの例外を認める理由";
  comment.setAttribute("aria-label", comment.placeholder);
  comment.value = state.comment || "";
  comment.addEventListener("input", () => { state.comment = comment.value; });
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
      record(key, {op: "replace_units", doc: doc.number, sentence: sentence.number, units,
        ...(detail && comment.value.trim() ? {comment: comment.value.trim()} : {}),
        ...(unusual.length ? {override: {reason: comment.value.trim(), ranges: unusual.map(item => {
          const i = units.indexOf(item);
          const start = units.slice(0, i).reduce((length, unit) => length + [...unit.surface].length, 0);
          return [start, start + [...item.surface].length];
        })}} : {})});
      editors.delete(key);
      draw();
    } catch (error) { warning.textContent = error.message; }
  };
  field.addEventListener("keydown", event => {
    if (event.key === "Enter" && !event.shiftKey) { event.preventDefault(); accept(); }
  });
  const actions = element("div", undefined, "actions");
  actions.append(button("OK", accept), button("キャンセル", () => { editors.delete(key); draw(); }));
  if (saved || sentence.direct_edits) actions.append(button("リバート", () => {
    record(key, sentence.direct_edits ? {op: "revert", doc: doc.number, sentence: sentence.number} : null);
    editors.delete(key);
    draw();
  }));
  if (detail) {
    actions.append(button("読みを分割", () => {
      try {
        const units = parseUnits(field.value);
        if (surfaceText(units) !== sentence.text) throw new Error("表記が原文と一致しません。");
        const choices = [];
        for (const [i, unit] of units.entries()) {
          const chars = [...unit.surface];
          for (let cut = 1; cut < chars.length; cut++) {
            const left = chars.slice(0, cut).join(""), right = chars.slice(cut).join("");
            for (const result of splitReading(unit.reading, left, right, doc.split_readings)) {
              choices.push({i, left, right, ...result});
            }
          }
        }
        warning.replaceChildren();
        if (!choices.length) warning.textContent = "辞書から復元できる分割候補がありません。";
        for (const {i, left, right, before, after} of choices) warning.append(button(
          left + "/" + before + "｜" + right + "/" + after, () => {
            units.splice(i, 1, {surface: left, reading: before}, {surface: right, reading: after});
            state.value = field.value = printUnits(units);
            warning.replaceChildren();
          }));
      } catch (error) { warning.textContent = error.message; }
    }));
  }
  box.append(field, comment, actions, warning);
  return box;
}

function renderDocument(doc) {
  const section = element("article", undefined, "document");
  section.id = "document-" + doc.number;
  const header = element("header", undefined, "toolbar");
  const detail = doc.state === "detail";
  header.append(element("h2", "文書 " + doc.number));
  section.append(header);
  if (doc.state === "excluded") {
    section.append(element("p", "この文書は除外されました。", "excluded-placeholder"));
    return section;
  }
  header.append(scopeActions(doc));
  for (const sentence of doc.sentences) {
    if (sentence.status === "excluded") {
      if (!detail) section.append(element("p", "この位置の文は除外されました。", "excluded-placeholder"));
      continue;
    }
    if (detail && !sentence.detail?.length) continue;
    const hasChange = sentence.dictionary?.length || sentence.units?.some(unit => unit.changes.length || unit.review.length);
    if ($("changed").checked && !hasChange) continue;
    const row = element("section", undefined, "sentence");
    row.id = "sentence-" + sentence.number;
    if (showSearch?.get(doc.number)?.has(sentence.number)) row.classList.add("search-hit");
    if (sentence.status.startsWith("skip_")) row.classList.add("skipped");
    const line = element("div", undefined, "line");
    const label = element("a", String(sentence.number), "id");
    label.href = "#sentence-" + sentence.number;
    const text = element("p", undefined, "text");
    const actions = scopeActions(doc, sentence);
    actions.classList.add("controls");
    if (detail || doc.state === "completed" || sentence.status === "boundary_review") {
      const key = doc.number + ":" + sentence.number + ":line";
      actions.prepend(button("⚒", () => {
        if (!editors.has(key)) editors.set(key, {value: printUnits(edits.get(key)?.units || sentence.units || [{surface: sentence.text}])});
        draw();
      }, "区切りと読みを編集"));
      if (sentence.direct_edits) actions.append(element("small", String(sentence.direct_edits)));
    }
    if (sentence.units) for (const unit of sentence.units) text.append(renderUnit(doc, sentence, unit));
    else text.append(groupText(sentence.text));
    line.append(label, text, actions);
    row.append(line);
    if (notes[sentence.status]) row.append(element("p", notes[sentence.status], "sentence-note"));
    if (sentence.dictionary?.length) {
      const entries = element("ul", undefined, "dictionary-notes");
      for (const entry of sentence.dictionary) {
        const proposed = entry.kind === "proposed";
        const term = entry.lemma && entry.lemma !== entry.surface ? entry.surface + " → " + entry.lemma : entry.surface;
        entries.append(element("li", (proposed ? "登録候補" : "辞書登録済み") + " · " + term + "（" + entry.reading + "）",
          proposed ? "dictionary-proposed" : "dictionary-registered"));
      }
      row.append(entries);
    }
    if (detail) for (const item of sentence.detail) {
      const span = item.span ? [...sentence.text].slice(...item.span).join("") + " · " : "";
      row.append(element("p", span + item.note_ja + (item.web_search ? "（ウェブ検索あり）" : ""), "sentence-note"));
    }
    const editKey = doc.number + ":" + sentence.number + ":line";
    if (editors.has(editKey) || edits.get(editKey)?.units) row.append(editorView(doc, sentence, detail));
    section.append(row);
  }
  return section;
}

async function draw(focus) {
  const current = ++renderVersion;
  renderIndex();
  record();
  reader.setAttribute("aria-busy", "true");
  try {
    const chosen = activeEntries().filter(entry => selected.has(entry.number));
    const loaded = await Promise.all(chosen.map(entry => loadDoc(entry.number)));
    if (current !== renderVersion) return;
    reader.replaceChildren(...loaded.map(renderDocument));
    $("status").textContent = chosen.length ? chosen.length + " 文書を表示中" :
      activeEntries().length ? "文書番号を選択してください。" : "表示できる文書はありません。";
    if (edits.size) $("status").textContent += " · 未提出 " + edits.size + " 件";
    if (focus) reader.querySelector('[data-focus="' + CSS.escape(focus) + '"]')?.focus({preventScroll: true});
  } catch (error) {
    if (current === renderVersion) $("status").textContent = error.message;
  } finally {
    if (current === renderVersion) reader.setAttribute("aria-busy", "false");
  }
}

function changeMode(next, name = queue) {
  mode = next;
  queue = name;
  page = 0;
  selected.clear();
  showSearch = null;
  $("query").value = "";
  $("queues").hidden = mode === "completed";
  $("search").hidden = mode !== "completed";
  for (const node of document.querySelectorAll("[data-queue]")) node.setAttribute("aria-pressed", node.dataset.queue === queue);
  $("in-progress").setAttribute("aria-pressed", mode === "in-progress");
  $("completed").setAttribute("aria-pressed", mode === "completed");
  draw();
}

function prepareIssue() {
  const active = document.activeElement;
  const windowRef = window.open("about:blank", "_blank");
  if (windowRef) windowRef.opener = null;
  const pending = [...edits.values()];
  if (mode === "in-progress") {
    for (const doc of activeEntries()) {
      if (doc.state !== "excluded" && selected.has(doc.number)) {
        pending.push({op: queue === "detail" ? "approve_details" : "approve_bulk", doc: doc.number});
      }
    }
  }
  const excluded = pending.filter(op => op.op === "exclude");
  const operations = pending.filter(op => op.op === "exclude" || !excluded.some(item => item.doc === op.doc &&
    (!item.sentence || item.sentence === op.sentence)));
  const ids = new Set(operations.map(op => op.doc));
  const payload = {
    format: "ja-yomi-review-issue-v1", submission: crypto.randomUUID(),
    revisions: Object.fromEntries(index.documents.filter(doc => ids.has(doc.number)).map(doc => [doc.number, doc.revision])),
    operations,
  };
  const privateNotes = {};
  payload.operations = operations.map(operation => {
    const {comment, override, ...publicOperation} = operation;
    const reference = [operation.doc, operation.sentence].join(":");
    if (comment || override) privateNotes[reference] = {comment, override};
    if (comment) publicOperation.private_comment = true;
    if (override) publicOperation.override_ranges = override.ranges;
    return publicOperation;
  });
  if (notesURL) URL.revokeObjectURL(notesURL);
  $("private-notes").hidden = !Object.keys(privateNotes).length;
  if (!$("private-notes").hidden) {
    notesURL = URL.createObjectURL(new Blob([JSON.stringify({submission: payload.submission, notes: privateNotes})],
      {type: "application/json"}));
    $("private-notes").href = notesURL;
  }
  const text = "```json\n" + JSON.stringify(payload, null, 2) + "\n```";
  const title = "読みコーパスの修正 · 文書 " + [...ids].join(", ");
  const url = index.issue_url + "?" + new URLSearchParams({title});
  $("payload").value = text;
  $("payload-box").hidden = false;
  $("payload-box").open = true;
  navigator.clipboard?.writeText(text).then(() => {
    $("status").textContent = "本文をコピーしました。新しいタブでイシュー本文に貼り付けてください。";
  }).catch(() => {
    $("payload").focus();
    $("payload").select();
  });
  if (windowRef) windowRef.location.replace(url);
  else {
    const link = element("a", "GitHub でイシューを開く");
    link.href = url;
    link.target = "_blank";
    link.rel = "noopener";
    $("payload-box").append(link);
  }
  active?.focus();
}

function configure() {
  let stored;
  try { stored = JSON.parse(localStorage.getItem(escapedKey + "-display")); } catch { stored = null; }
  for (const id of controls) {
    const node = $(id);
    if (stored?.[id] !== undefined) {
      if (node.type === "checkbox") node.checked = stored[id];
      else node.value = stored[id];
    }
    node.addEventListener("input", () => { settings(); if (id === "changed") draw(); });
  }
  settings();
  $("in-progress").addEventListener("click", () => changeMode("in-progress"));
  $("completed").addEventListener("click", () => changeMode("completed"));
  for (const node of document.querySelectorAll("[data-queue]")) node.addEventListener("click", () => changeMode("in-progress", node.dataset.queue));
  $("select-next").addEventListener("click", () => {
    const limit = Math.min(100, Math.max(1, Number($("next-count").value) || 1));
    for (const doc of activeEntries().filter(doc => !selected.has(doc.number)).slice(0, limit)) selected.add(doc.number);
    draw();
  });
  $("clear-selection").addEventListener("click", () => { selected.clear(); draw(); });
  $("jump").addEventListener("submit", async event => {
    event.preventDefault();
    const number = Number($("document-number").value);
    const position = activeEntries().findIndex(doc => doc.number === number);
    if (position < 0) { $("status").textContent = "この一覧に文書 " + number + " はありません。"; return; }
    page = Math.floor(position / perPage);
    selected.add(number);
    await draw();
    $("document-" + number)?.scrollIntoView();
  });
  $("prev-page").addEventListener("click", () => { page--; renderIndex(); });
  $("next-page").addEventListener("click", () => { page++; renderIndex(); });
  $("submit").addEventListener("click", prepareIssue);
  $("reset-search").addEventListener("click", () => { showSearch = null; $("query").value = ""; page = 0; draw(); });
  $("search").addEventListener("submit", async event => {
    event.preventDefault();
    const query = $("query").value;
    if (!query.trim()) return;
    $("status").textContent = "検索中です。";
    try {
      const hits = new Map();
      const entries = index.documents.filter(doc => doc.state === "completed");
      for (let i = 0; i < entries.length; i += 12) {
        const batch = await Promise.all(entries.slice(i, i + 12).map(doc => loadDoc(doc.number)));
        for (const doc of batch) {
          const ids = new Set(doc.sentences.filter(sentence => matches(sentence, query)).map(sentence => sentence.number));
          if (ids.size) hits.set(doc.number, ids);
        }
      }
      showSearch = hits;
      page = 0;
      selected.clear();
      draw();
    } catch (error) { $("status").textContent = error.message; }
  });
}

try {
  const response = await fetch("index.json");
  if (!response.ok) throw new Error("文書一覧を読み込めませんでした。");
  index = await response.json();
  configure();
  const first = activeEntries()[0];
  if (first) selected.add(first.number);
  draw();
} catch (error) { $("status").textContent = error.message; }
