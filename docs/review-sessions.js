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

export function staleDocuments(session, index) {
  const revisions = new Map(index.documents.map(doc => [doc.number, doc.revision]));
  return session.docs.filter(doc => revisions.get(doc.number) !== doc.revision).map(doc => doc.number);
}

export function prepareSubmission(session, selected, edits, candidateKeys = new Set()) {
  const pending = edits.filter(op => selected.has(op.doc));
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
    revisions,
    operations: operations.map(operation => {
      const {comment, override, ...publicOperation} = operation;
      const reference = [operation.doc, operation.sentence].join(":");
      if (comment || override) privateNotes[reference] = {comment, override};
      if (comment) publicOperation.private_comment = true;
      if (override) publicOperation.override_ranges = override.ranges;
      return publicOperation;
    }),
  };
  if (session.mode === "in-progress" && candidateKeys.size) {
    payload.dictionary_review = {disabled: (session.dictionaryDisabled ?? []).filter(key => candidateKeys.has(key))};
  }
  return {payload, privateNotes};
}
