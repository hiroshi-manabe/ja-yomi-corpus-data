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
    if (receipt?.status === "applied") continue;
    next.push(receipt?.status === "rejected" ? {...session, phase: "rejected", receipt} : session);
  }
  return next.length !== sessions.length || next.some((item, i) => item !== sessions[i]) ? next : sessions;
}

export function submissionReservation(sessions, index, number, activeId) {
  return sessions.find(session => session.id !== activeId && session.phase !== "rejected" &&
    session.docs.some(doc => doc.number === number &&
      (session.phase !== "prepared" || index.documents.some(current =>
        current.number === number && current.revision === doc.revision))));
}

export function staleDocuments(session, index) {
  const revisions = new Map(index.documents.map(doc => [doc.number, doc.revision]));
  return session.docs.filter(doc => revisions.get(doc.number) !== doc.revision).map(doc => doc.number);
}

export function candidateKey(entry) {
  return JSON.stringify([entry.surface, entry.reading]);
}

export function dictionaryVotes(docs, include = () => true) {
  const candidates = new Map();
  for (const doc of [...docs].sort((a, b) => a.number - b.number)) {
    for (const row of doc.sentences) {
      if (row.status !== "draft" || doc.skipped || !include(doc, row)) continue;
      for (const entry of row.dictionary ?? []) {
        if (entry.kind !== "candidate") continue;
        const key = candidateKey(entry);
        if (!candidates.has(key)) candidates.set(key, new Map());
        const votes = candidates.get(key);
        if (!votes.has(doc.number)) votes.set(doc.number, new Map());
        const decision = entry.decision;
        const {lemma, reading, pos} = decision.proposal ?? {};
        const signature = JSON.stringify([lemma, reading, pos]);
        const decisions = votes.get(doc.number);
        if (!decisions.has(signature)) decisions.set(signature, {...decision, reasons: new Set()});
        decisions.get(signature).reasons.add(decision.reason);
      }
    }
  }
  return new Map([...candidates].map(([key, documents]) => {
    const counts = new Map();
    for (const decisions of documents.values()) {
      if (decisions.size !== 1) continue;
      const [signature, {proposal}] = decisions.entries().next().value;
      if (!proposal) continue;
      const count = (counts.get(signature)?.count ?? 0) + 1;
      counts.set(signature, {proposal, count});
    }
    const [best, second] = [...counts.values()].sort((a, b) => b.count - a.count);
    const proposal = best && best.count !== second?.count ? best.proposal : null;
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
  ["replace_range", "replace_units", "reading", "clear", "split_reading", "keep_kana_boundary", "resolve_boundary", "revert"].includes(op.op);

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
    revisions,
    operations: operations.map(operation => {
      if (operation.op === "review_comment") return operation;
      const {comment, override, ...publicOperation} = operation;
      const reference = [operation.doc, operation.sentence].join(":");
      if (comment || override) privateNotes[reference] = {comment, override};
      if (comment) publicOperation.private_comment = true;
      if (override) publicOperation.override_ranges = override.ranges;
      return publicOperation;
    }),
  };
  if (session.mode === "in-progress" && (candidateKeys.size || votes.size)) {
    payload.dictionary_review = {disabled: (session.dictionaryDisabled ?? []).filter(key => candidateKeys.has(key))};
    if (votes.size) {
      const enabled = {}, support = {};
      for (const [key, submitted] of votes) {
        const vote = session.dictionaryDecisions?.[key] ?? submitted;
        if (!(session.dictionaryOverrides?.[key] ?? vote.enabled)) continue;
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
