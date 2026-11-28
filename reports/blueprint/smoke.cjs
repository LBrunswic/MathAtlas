// Headless smoke test of the blueprint page: load it, click into a property, an implication, a pair,
// a transfer along a nesting, a counterexample with a conjunctive `from`, an open pair, a pair refuted
// only off ETT's spacetimes, a pair implied through a [[fact]], a pair refuted only by a counterexample
// read backwards, a counterexample's backward reading, a conditional transfer, an edge hypothesis (its
// Lean name, reads, what, note, the consequences naming it and the binder rows using it, against DATA),
// a consequence's edge_hypotheses as links, every property's time-reversal line (its `dual` key, against
// DATA: lemma and location, shape, the node a one-sided one introduces, followed there and back; never an
// extra), a binder row with an edge id (a link to its panel, not a
// ghost), a binder row and a roadmap target, at desktop and phone width, in both colour schemes; count
// page errors (uncaught exceptions). The matrix's cells and key are counted
// against tools/ladder.py's summary (classified, implied under standing only, refuted off the ambient
// only), and the edge hypotheses and the consequences naming them against its edge_hypotheses and
// edge_consequences. Exit 1 on any page error, on a click that does not open its panel and on a count
// that differs. The page's ladder line against `tools/ladder.py check` is the Makefile's `agree`, and
// each binder's verdict against `tools/binder.py check`'s its `agree-binders`, not this file's.
//
// Implications are clicked where they are drawn: every segment of every implication (a single premise's
// arrow; a conjunction's segment per premise into its ∧ junction and the one out of it), on its line and
// 4 px beside it, plus every junction. The points come from the drawing's geometry alone (segmentPoints),
// never from the page's hit-testing, which is what is under test.
//
// A check whose case the ladder does not have says so and passes; SMOKE_REQUIRE lists the cases that
// must be present (fact, backward, reads-back, conditional, edge-cons, binder-eh, dual, dual-intro), as for a trial page
// built from a ladder written to have them (build.py --ladder).
//
//   PLAYWRIGHT=<.../node_modules/playwright> node smoke.cjs index.html     (SHOTS=DIR keeps screenshots)
const path = require("path");
const pw = require(process.env.PLAYWRIGHT || "playwright");

const file = path.resolve(process.argv[2] || "index.html");
const shots = process.env.SHOTS || "";
const REQ = new Set((process.env.SMOKE_REQUIRE || "").split(/[\s,]+/).filter(Boolean));
// a case the page does not have: a pass with `why`, unless SMOKE_REQUIRE asks for it
const absent = (kind, why) => { if (REQ.has(kind)) throw new Error("SMOKE_REQUIRE=" + kind + ": " + why); return why; };

async function run(browser, opts, label, steps) {
  const ctx = await browser.newContext(opts);
  const page = await ctx.newPage();
  const errors = [], consoleErrors = [], failed = [];
  page.on("pageerror", e => errors.push(String(e && e.message || e)));
  page.on("console", m => { if (m.type() === "error") consoleErrors.push(m.text()); });
  page.on("requestfailed", r => failed.push(r.url() + " " + (r.failure() || {}).errorText));
  await page.goto("file://" + file, { waitUntil: "networkidle" });
  const out = { label, checks: [] };
  const check = async (what, fn) => {
    try { const v = await fn(); out.checks.push([what, "ok", v]); }
    catch (e) { out.checks.push([what, "FAIL", String(e.message || e).split("\n")[0]]); }
  };
  await steps(page, check, out);
  if (shots) await page.screenshot({ path: path.join(shots, `blueprint-${label}.png`) });
  Object.assign(out, { pageErrors: errors, consoleErrors, failedRequests: failed });
  await ctx.close();
  return out;
}

const panelH2 = page => page.locator("#panel h2").first().innerText();
const OFF = 4;   // px beside the drawn line: a click as a reader makes it, not a pixel-exact one

/* In the page: for each drawn segment of each implication, the point of its line (or `off` px beside it,
   along the normal) farthest from every other implication's line, outside every node, other junction
   and other `under` label, inside the visible graph and under no HTML overlay (zoom tools, legend).
   `clr` is that point's distance in px to the nearest other implication's line; with `hi`, only points
   with clr <= hi count (a point inside another implication's hit area). */
function segmentPoints(off, hi = Infinity) {
  const world = document.querySelector("#world"), svg = world.ownerSVGElement, sr = svg.getBoundingClientRect();
  const k = world.getScreenCTM().a, step = Math.max(0.5, 1.5 / k);
  const scr = (el, p) => new DOMPoint(p.x, p.y).matrixTransform(el.getScreenCTM());
  const segs = [...world.querySelectorAll(".edge")].map(g => {
    const p = g.querySelector("path.vis"), n = p.getTotalLength(), pts = [];
    for (let d = 0; d <= n; d += step) pts.push(scr(p, p.getPointAtLength(d)));
    return { g, i: +g.dataset.i, p, n, pts }; });
  const own = el => +(el.closest(".edge, .junction") || { dataset: { i: -1 } }).dataset.i;
  const boxes = [...world.querySelectorAll(".node, .junction, .edge text")].map(el => ({ i: el.matches(".node") ? -1 : own(el), r: el.getBoundingClientRect() }));
  const right = Math.min(sr.right, innerWidth) - 2, bottom = Math.min(sr.bottom, innerHeight) - 2;
  return segs.map(S => {
    const others = segs.filter(o => o.i !== S.i).flatMap(o => o.pts), bx = boxes.filter(b => b.i !== S.i);
    let best = null;
    for (let t = 0.08; t <= 0.921; t += 0.01) {
      const a = scr(S.p, S.p.getPointAtLength(S.n * t)), b = scr(S.p, S.p.getPointAtLength(Math.min(S.n, S.n * t + 1))), c = scr(S.p, S.p.getPointAtLength(Math.max(0, S.n * t - 1)));
      const tx = b.x - c.x, ty = b.y - c.y, tl = Math.hypot(tx, ty) || 1;
      for (const sg of off ? [1, -1] : [0]) {
        const q = { x: a.x - sg * off * ty / tl, y: a.y + sg * off * tx / tl };
        if (q.x < sr.left + 2 || q.y < sr.top + 2 || q.x > right || q.y > bottom) continue;
        const top = document.elementFromPoint(q.x, q.y); if (!top || !svg.contains(top)) continue;
        if (bx.some(B => q.x > B.r.left - 6 && q.x < B.r.right + 6 && q.y > B.r.top - 6 && q.y < B.r.bottom + 6)) continue;
        let clr = Infinity; for (const o of others) clr = Math.min(clr, Math.hypot(o.x - q.x, o.y - q.y));
        if (clr <= hi && (!best || clr > best.clr)) best = { x: q.x, y: q.y, clr };
      }
    }
    return { i: S.i, seg: S.g.dataset.v + " → " + S.g.dataset.w, ...(best || { x: null }) };
  });
}
const implText = (page, i) => page.evaluate(i => { const e = DATA.ladder.implies[i]; return e.from.join(" ∧ ") + " ⇒ " + e.to; }, i);
/* Back to the ladder's overview (Escape), then click or tap (x, y): the panel's heading, once it is `want` or after 400 ms. */
const segmentPointsIn = (page, off, hi) => page.evaluate(`(${segmentPoints})(${off}, ${hi})`);
async function clickTo(page, x, y, want, tap) {
  await page.keyboard.press("Escape");
  await page.waitForFunction(() => location.hash === "#/ladder" && !document.querySelector("#panel h2.mono"), null, { timeout: 2000 });
  if (tap) await page.touchscreen.tap(x, y); else await page.mouse.click(x, y);
  await page.waitForFunction(w => { const h = document.querySelector("#panel h2"); return h && h.innerText === w; }, want, { timeout: 400 }).catch(() => {});
  return panelH2(page);
}
/* The open implication's panel against DATA: its witness, its `under` when it has one, its premises and conclusion. */
const edgePanel = page => page.evaluate(() => {
  const i = +decodeURIComponent(location.hash).split("/").pop(), e = DATA.ladder.implies[i], P = document.querySelector("#panel");
  const sec = name => { const h = [...P.querySelectorAll("h3")].find(h => h.textContent.trim() === name); return h && h.parentElement; };
  const bad = [], w = sec("Witness"), u = sec("under"), pr = sec("Premises and conclusion");
  if (!w || w.querySelector(".mono").textContent !== e.witness) bad.push("witness");
  if (e.under ? !u || u.querySelector("p").textContent !== e.under : !!u) bad.push("under");
  if (!pr || [...pr.querySelectorAll(".pl")].map(b => b.textContent).join("|") !== [...e.from, e.to].join("|")) bad.push("premises");
  if (bad.length) throw new Error("panel of " + e.from.join(" ∧ ") + " ⇒ " + e.to + " lacks " + bad.join(", "));
  return `witness ${e.witness}${e.under ? ", under" : ""}, ${e.from.length} premise(s)`; });
// the panel's heading once it differs from `before`
const nextH2 = async (page, before) => { await page.waitForFunction(b => { const h = document.querySelector("#panel h2"); return h && h.innerText !== b; }, before, { timeout: 5000 }).catch(() => {}); return panelH2(page); };
// the panel's heading once it is `want` (or after 5 s)
const toH2 = async (page, want) => { await page.waitForFunction(w => { const h = document.querySelector("#panel h2"); return h && h.innerText === w; }, want, { timeout: 5000 }).catch(() => {}); return panelH2(page); };
// the text of the panel section headed `name` (an h3, matched by its start)
const section = (page, name) => page.evaluate(n => { const h = [...document.querySelectorAll("#panel h3")].find(h => h.textContent.trim().toUpperCase().startsWith(n.toUpperCase())); return h ? h.parentElement.innerText : null; }, name);
/* The open transfer's panel against DATA: its title, its witness or counterexample, every id asked besides. */
const transferPanel = page => page.evaluate(() => {
  const k = +decodeURIComponent(location.hash).split("/").pop(), t = DATA.ladder.transfers[k], P = document.querySelector("#panel");
  const sec = name => { const h = [...P.querySelectorAll("h3")].find(h => h.textContent.trim() === name); return h && h.parentElement; };
  const bad = [], w = sec(t.kind === "witness" ? "Witness" : "Counterexample"), asked = sec("Asked besides");
  if (P.querySelector("h2").innerText !== transferTitle(t)) bad.push("title");
  if (!w || w.querySelector(".mono").textContent !== t.name) bad.push(t.kind);
  const got = asked ? [...asked.querySelectorAll(".pl")].map(b => b.textContent) : [];
  if (got.join("|") !== [...t.src, ...t.tgt].join("|")) bad.push("ids asked besides");
  if (bad.length) throw new Error("panel of transfer " + k + " lacks " + bad.join(", "));
  return `${transferTitle(t)}: ${t.name}, ${t.src.length} + ${t.tgt.length} ids asked besides`; });

/* What DATA says the panel of edge hypothesis `id` lists: the witnesses of the consequences whose
   edge_hypotheses name it, and the binder rows (slug/label) naming it as localisation, open_localisation
   or proves, read off DATA here, not through the page's own functions. */
const ehExpected = (page, id) => page.evaluate(id => ({
  cons: DATA.ladder.cons.filter(c => (c.eh || []).includes(id)).map(c => c.witness),
  noAt: DATA.ladder.cons.filter(c => (c.eh || []).includes(id) && !c.at.length).map(c => c.witness),
  rows: DATA.binders.flatMap(B => B.rows.filter(r => r.loc.includes(id) || r.open.includes(id) || r.geo.some(g => g.proves.includes(id))).map(r => B.slug + "/" + r.label)) }), id);
/* The open edge hypothesis's panel against DATA (its entry, ehExpected): Lean name and location, reads,
   what, note, every consequence naming it and every binder row using it. */
const ehPanel = (page, id) => page.evaluate(id => {
  const x = DATA.ladder.edges.find(e => e.id === id), P = document.querySelector("#panel"), bad = [];
  const q = s => P.querySelector(s), txt = s => (q(s) || {}).innerText || "";
  if (P.querySelector("h2").innerText !== id) bad.push("heading " + P.querySelector("h2").innerText);
  if (!q(".eh-lean .mono") || q(".eh-lean .mono").textContent !== x.lean) bad.push("Lean name");
  if (x.leanloc ? !txt(".eh-lean .loc").includes(x.leanloc) : true) bad.push("Lean location " + (x.leanloc || "(unresolved)"));
  if (x.reads && !txt(".eh-reads").includes(x.reads)) bad.push("reads");
  if (!P.innerText.includes(x.what)) bad.push("what");
  if (x.note && !txt(".eh-note").includes(x.note)) bad.push("note");
  const cons = [...P.querySelectorAll(".eh-cons li[data-w]")].map(li => li.dataset.w);
  const rows = [...P.querySelectorAll('.eh-binders button[data-go^="#/binders/"]')].map(b => decodeURIComponent(b.dataset.go).split("/").slice(2).join("/"));
  const want = { cons: DATA.ladder.cons.filter(c => (c.eh || []).includes(id)).map(c => c.witness),
    rows: DATA.binders.flatMap(B => B.rows.filter(r => r.loc.includes(id) || r.open.includes(id) || r.geo.some(g => g.proves.includes(id))).map(r => B.slug + "/" + r.label)) };
  if (cons.join("|") !== want.cons.join("|")) bad.push(`consequences ${cons.length}, DATA ${want.cons.length}`);
  if (rows.join("|") !== want.rows.join("|")) bad.push(`binder rows ${rows.length}, DATA ${want.rows.length}`);
  const h = [...P.querySelectorAll("h3")].map(h => h.textContent);
  if (!h.includes(`Consequences naming it (${want.cons.length})`)) bad.push("the consequences' heading");
  if (!h.includes(`In the binders (${want.rows.length})`)) bad.push("the binders' heading");
  if (bad.length) throw new Error("panel of " + id + ": " + bad.join(", "));
  return `${id}: ${x.lean} at ${x.leanloc}; ${want.cons.length} consequence(s), ${want.rows.length} binder row(s)`; }, id);

(async () => {
  const browser = await pw.chromium.launch();
  const results = [];
  results.push(await run(browser, { viewport: { width: 1440, height: 900 }, colorScheme: "light" }, "desktop-light", async (page, check, out) => {
    out.counts = await page.evaluate(() => ({
      properties: DATA.ladder.props.length, nodesDrawn: document.querySelectorAll("#world .node").length,
      implications: DATA.ladder.implies.length, edgesDrawn: new Set([...document.querySelectorAll("#world .edge")].map(e => e.dataset.i)).size,
      within: DATA.ladder.summary.within, classified: DATA.ladder.summary.classified, illTyped: DATA.ladder.summary.ill_typed,
      impliedStanding: DATA.ladder.summary.implied_standing, failsOff: DATA.ladder.summary.fails_off,
      counterexamplesOff: DATA.ladder.fails.filter(f => f.onAmbient === false).length,
      transfers: DATA.ladder.transfers.length, violations: DATA.ladder.errors.length,
      consequences: DATA.ladder.cons.length, binders: DATA.binders.map(b => b.slug + ":" + b.rows.length).join(", "),
      targets: DATA.road.targets.length }));
    await check("the overview shows tools/ladder.py check's line and its violations", async () => {
      const [line, errs, shown] = await page.evaluate(() => [DATA.ladder.line, DATA.ladder.errors.length, document.querySelectorAll("#panel p.err").length]);
      const txt = await section(page, "tools/ladder.py check");
      if (!txt || !txt.includes(line)) throw new Error("the panel does not show " + line);
      if (shown !== errs) throw new Error(`${shown} violation(s) shown, ${errs} in DATA`);
      return line.replace(/^ladder: [^;]*; /, "") + ` (${errs} violation(s) shown)`; });
    await check("the overview links every edge hypothesis; its counts are tools/ladder.py's summary's (edge_hypotheses, edge_consequences)", async () => {
      const r = await page.evaluate(() => { const L = DATA.ladder, S = L.summary, bad = [];
        const n = (L.edges || []).length, k = L.cons.filter(c => (c.eh || []).length).length, noAt = L.cons.filter(c => !c.at.length).length;
        if (S.edge_hypotheses !== n) bad.push(`${n} edge hypotheses in DATA, the summary says ${S.edge_hypotheses}`);
        if (S.edge_consequences !== k) bad.push(`${k} consequences naming one in DATA, the summary says ${S.edge_consequences}`);
        const links = [...document.querySelectorAll('#ov-eh button[data-go^="#/ladder/eh/"]')].map(b => decodeURIComponent(b.dataset.go.split("/").pop()));
        if (links.join("|") !== L.edges.map(e => e.id).join("|")) bad.push("the overview links " + (links.join(", ") || "none"));
        const stat = [...document.querySelectorAll("#panel .stat div")].find(d => /^edge hypotheses/.test(d.querySelector("span").innerText));
        if (!stat || +stat.querySelector("b").innerText !== n) bad.push("the overview's count of edge hypotheses");
        if (L.cons.some(c => !c.at.length && !(c.eh || []).length)) bad.push("a consequence with neither at nor edge_hypotheses");
        return { bad, n, k, noAt }; });
      if (r.bad.length) throw new Error(r.bad.join("; "));
      return `${r.n} edge hypotheses linked; ${r.k} consequence(s) naming one, ${r.noAt} without at`; });
    await check("click an edge hypothesis: Lean name, reads, what, note, its consequences and binder rows against DATA; follow a binder row", async () => {
      const id = await page.evaluate(() => { const E = DATA.ladder.edges || [], n = id => DATA.binders.reduce((a, B) => a + B.rows.filter(r => r.loc.includes(id) || r.geo.some(g => g.proves.includes(id))).length, 0);
        return E.length ? E.slice().sort((a, b) => n(b.id) - n(a.id))[0].id : null; });
      if (!id) return "no [[edge_hypothesis]] in the ladder";
      await page.locator(`#ov-eh button[data-go="#/ladder/eh/${encodeURIComponent(id)}"]`).click();
      if (await toH2(page, id) !== id) throw new Error("panel shows " + await panelH2(page));
      const said = await ehPanel(page, id), w = await ehExpected(page, id);
      if (!w.rows.length) return said;
      await page.locator('#panel .eh-binders button[data-go^="#/binders/"]').first().click();
      await page.waitForFunction(r => decodeURIComponent(location.hash) === "#/binders/" + r, w.rows[0], { timeout: 3000 });
      const h = await panelH2(page), eh = await page.locator(`#panel .pl.eh[data-go="#/ladder/eh/${encodeURIComponent(id)}"]`).count();
      if (!eh) throw new Error(`the row ${w.rows[0]} does not link ${id} back`);
      await page.evaluate(() => { location.hash = "#/ladder"; }); await page.waitForFunction(() => !document.querySelector("#panel h2.mono"), null, { timeout: 2000 });
      return `${said}; -> ${w.rows[0]} (${h}), which links it back`; });
    await check("every edge hypothesis's panel lists the consequences naming it (with or without at) and the binder rows using it", async () => {
      const E = await page.evaluate(() => (DATA.ladder.edges || []).map(e => e.id)), out = [];
      for (const id of E) { await page.evaluate(id => { location.hash = "#/ladder/eh/" + encodeURIComponent(id); }, id);
        if (await toH2(page, id) !== id) throw new Error(id + ": panel shows " + await panelH2(page));
        await ehPanel(page, id); const w = await ehExpected(page, id); out.push(`${id} ${w.cons.length}/${w.rows.length}`); }
      const lost = await page.evaluate(() => DATA.ladder.cons.filter(c => !c.at.length && !(c.eh || []).some(x => (DATA.ladder.edges || []).some(e => e.id === x))).map(c => c.witness));
      if (lost.length) throw new Error("listed in no panel: " + lost.join(", "));
      await page.evaluate(() => { location.hash = "#/ladder"; }); await page.waitForFunction(() => !document.querySelector("#panel h2.mono"), null, { timeout: 2000 });
      return E.length ? E.length + " panels (consequences/binder rows): " + out.join(", ") : "no [[edge_hypothesis]] in the ladder"; });
    await check("a consequence's edge_hypotheses are links to their panels, not an extra; one without at is listed in its edge hypotheses' panels", async () => {
      const c = await page.evaluate(() => { const L = DATA.ladder, k = L.cons.findIndex(c => (c.eh || []).length && !c.at.length), j = k >= 0 ? k : L.cons.findIndex(c => (c.eh || []).length);
        return j >= 0 ? L.cons[j] : null; });
      if (!c) return absent("edge-cons", `no consequence names an edge hypothesis (tools/ladder.py summary: edge_consequences ${await page.evaluate(() => DATA.ladder.summary.edge_consequences)})`);
      const where = [...c.eh.map(x => ["#/ladder/eh/" + encodeURIComponent(x), x]), ...(c.at.length === 1 ? [["#/ladder/p/" + encodeURIComponent(c.at[0]), c.at[0]]] : [])];
      for (const [h, h2] of where) {
        await page.evaluate(h => { location.hash = h; }, h);
        if (await toH2(page, h2) !== h2) throw new Error(`${decodeURIComponent(h)} shows ` + await panelH2(page));
        const r = await page.evaluate(w => { const li = [...document.querySelectorAll("#panel li[data-w]")].find(li => li.dataset.w === w); if (!li) return null;
          return { links: [...li.querySelectorAll('.cons-eh button[data-go^="#/ladder/eh/"]')].map(b => decodeURIComponent(b.dataset.go.split("/").pop())), extra: /edge_hypotheses:/.test(li.querySelector(".prov")?.innerText || "") }; }, c.witness);
        if (!r) throw new Error(`${c.witness} is not listed at ${decodeURIComponent(h)}`);
        if (r.links.join("|") !== c.eh.join("|")) throw new Error(`at ${decodeURIComponent(h)} its edge hypotheses are linked as ${r.links.join(", ")}`);
        if (r.extra) throw new Error("edge_hypotheses is printed as an extra key"); }
      const b = page.locator(`#panel li[data-w="${c.witness}"] .cons-eh button`).first(), id = decodeURIComponent((await b.getAttribute("data-go")).split("/").pop());
      await b.click(); if (await toH2(page, id) !== id) throw new Error("the link opened " + await panelH2(page));
      await page.evaluate(() => { location.hash = "#/ladder"; }); await page.waitForFunction(() => !document.querySelector("#panel h2.mono"), null, { timeout: 2000 });
      return `${c.witness} (${c.at.length ? "at " + c.at.join(" ∧ ") : "no at"}; edge hypotheses ${c.eh.join(", ")}): linked in ${where.map(w => decodeURIComponent(w[0])).join(", ")}`; });
    const first = await page.evaluate(() => DATA.ladder.props.find(p => DATA.ladder.implies.some(e => e.from.includes(p.id)))?.id || DATA.ladder.props[0].id);
    await check("click property " + first, async () => {
      const before = await panelH2(page);
      await page.locator(`#world .node[data-id="${first}"]`).click();
      const h = await nextH2(page, before); if (h !== first) throw new Error("panel shows " + h); return h; });
    await check("every property panel shows its dual key as its time-reversal line (lemma and location, shape, the node it introduces, the one-sided nodes introducing it), none as an extra", async () => {
      const ids = await page.evaluate(() => DATA.ladder.props.map(p => p.id));
      const asExtra = await page.evaluate(() => DATA.ladder.props.filter(p => "dual" in (p.extra || {})).map(p => p.id));
      if (asExtra.length) throw new Error(`${asExtra.length} propert${asExtra.length > 1 ? "ies carry" : "y carries"} dual as an extra in DATA: ${asExtra.join(", ")}`);
      const tally = { two: 0, one: 0, by: 0, shape: 0, refused: 0, none: 0 };
      for (const id of ids) {
        await page.evaluate(i => { location.hash = "#/ladder/p/" + encodeURIComponent(i); }, id);
        if (await toH2(page, id) !== id) throw new Error(id + ": panel shows " + await panelH2(page));
        const r = await page.evaluate(id => {
          const L = DATA.ladder, p = L.props.find(x => x.id === id), d = p.dual, P = document.querySelector("#panel"), tr = P.querySelector(".tr"), bad = [];
          // what DATA says the line holds, read here and not through the page's own functions
          const by = L.props.filter(x => x.dual && x.dual.introduces === id).map(x => x.id), any = L.props.some(x => x.dual);
          if ([...P.querySelectorAll(".prov > div")].some(div => /^dual:/.test(div.innerText.trim()))) bad.push("dual printed as an extra");
          if (!d && !by.length) {
            const want = any && (p.sort === "causality" || p.sort === "pair");
            if (want ? !tr || tr.dataset.side !== "none" : !!tr) bad.push(want ? "no line saying it has no dual key" : "a time-reversal section without a dual key");
            return { bad, kind: "none" }; }
          if (!tr) return { bad: ["no time-reversal section"], kind: "" };
          if (d && d.lemma != null) {
            const m = tr.querySelector(".tr-lemma .mono"), loc = tr.querySelector(".tr-lemma .loc");
            if (!m || m.textContent !== d.lemma) bad.push("lemma " + (m ? m.textContent : "missing"));
            if (d.loc ? !loc || !loc.innerText.includes(d.loc) : !loc || !/not the full name/.test(loc.innerText)) bad.push("location " + (d.loc || "(unresolved)"));
            const chip = tr.querySelector(".tr-shape");
            if (d.shape ? !chip || chip.dataset.shape !== d.shape : !!chip) bad.push("shape " + (d.shape || "(none read)") + ", shown " + (chip ? chip.dataset.shape : "none"));
            if (d.introduces) {
              const link = tr.querySelector(`.tr-intro button.pl[data-go="#/ladder/p/${encodeURIComponent(d.introduces)}"]`);
              if (L.props.some(x => x.id === d.introduces) ? !link : !tr.querySelector(".tr-intro .pl.ghost")) bad.push("the link to " + d.introduces); }
          } else if (d && !/as written/.test(tr.innerText)) bad.push("the key as written");
          const errs = [...tr.querySelectorAll("p.err")].map(e => e.innerText);
          for (const w of (d && d.faults) || []) if (!errs.some(e => e.includes("property " + id + ": dual: " + w))) bad.push("check's violation " + w);
          const shownBy = [...tr.querySelectorAll(".tr-by button.pl")].map(b => b.textContent);
          if (shownBy.join("|") !== by.join("|")) bad.push(`introduced by ${shownBy.join(", ") || "none"}, DATA ${by.join(", ") || "none"}`);
          return { bad, kind: !d ? "by-only" : d.introduces ? "one" : d.lemma != null ? "two" : "written", by: by.length, shape: !!(d && d.shape), refused: !!(d && (d.faults || []).length) }; }, id);
        if (r.bad.length) throw new Error(id + ": " + r.bad.join("; "));
        if (r.kind in tally) tally[r.kind]++;
        if (r.by) tally.by++; if (r.shape) tally.shape++; if (r.refused) tally.refused++;
      }
      await page.evaluate(() => { location.hash = "#/ladder"; }); await page.waitForFunction(() => !document.querySelector("#panel h2.mono"), null, { timeout: 2000 });
      if (!tally.two && !tally.one) return absent("dual", `no property carries a dual key (${ids.length} panels, none shows a time-reversal line)`);
      return `${ids.length} panels: ${tally.two} two-sided, ${tally.one} one-sided, ${tally.shape} with the shape dual_keys reads, ${tally.refused} refused, ${tally.by} introduced by a one-sided node, ${tally.none} without a key; 0 extras (DATA: 0 properties carry dual as an extra)`; });
    await check("a one-sided node's time-reversal line links the node it introduces; that panel lists it back", async () => {
      const q = await page.evaluate(() => { const L = DATA.ladder, p = L.props.find(x => x.dual && x.dual.introduces && L.props.some(y => y.id === x.dual.introduces));
        return p ? { one: p.id, two: p.dual.introduces, lemma: p.dual.lemma, shape: p.dual.shape || "" } : null; });
      if (!q) return absent("dual-intro", "no one-sided node introduces a property of the ladder");
      await page.evaluate(i => { location.hash = "#/ladder/p/" + encodeURIComponent(i); }, q.one);
      if (await toH2(page, q.one) !== q.one) throw new Error("panel shows " + await panelH2(page));
      await page.locator(`#panel .tr-intro button.pl[data-go="#/ladder/p/${encodeURIComponent(q.two)}"]`).click();
      if (await toH2(page, q.two) !== q.two) throw new Error("the introduction link opened " + await panelH2(page));
      const back = page.locator(`#panel .tr-by button.pl[data-go="#/ladder/p/${encodeURIComponent(q.one)}"]`);
      if (!(await back.count())) throw new Error(`the panel of ${q.two} does not list ${q.one} as introducing it`);
      await back.click(); if (await toH2(page, q.one) !== q.one) throw new Error("the link back opened " + await panelH2(page));
      await page.evaluate(() => { location.hash = "#/ladder"; }); await page.waitForFunction(() => !document.querySelector("#panel h2.mono"), null, { timeout: 2000 });
      return `${q.one} introduces ${q.two} by ${q.lemma}${q.shape ? " (" + q.shape + ")" : ""}: linked, and ${q.two} lists ${q.one} back`; });
    await page.click("#zfit");   // the whole ladder in view, as on load (selecting a property may have centred on it)
    for (const off of [0, OFF]) await check(`click every drawn segment of every implication ${off ? off + " px beside" : "on"} its line`, async () => {
      const pts = await segmentPointsIn(page, off, Infinity), miss = [], bad = [];
      for (const q of pts) {
        const want = await implText(page, q.i);
        if (q.x == null || q.clr < off + 3) { miss.push(want + " [" + q.seg + "]"); continue; }
        const h = await clickTo(page, q.x, q.y, want);
        if (h !== want) bad.push(`${want} [${q.seg}] at (${q.x.toFixed(0)},${q.y.toFixed(0)}) opened ${h}`);
      }
      if (miss.length) throw new Error("no clear point to click on " + miss.join("; "));
      if (bad.length) throw new Error(`${bad.length} of ${pts.length} clicks: ` + bad.slice(0, 3).join("; ") + (bad.length > 3 ? "; …" : ""));
      const n = await page.evaluate(() => DATA.ladder.implies.map(e => e.from.length > 1));
      const is = [...new Set(pts.map(q => q.i))];
      return `${pts.length} segments of ${is.length} implications (${is.filter(i => !n[i]).length} single-premise, ${is.filter(i => n[i]).length} conjunctive), each opened its own`; });
    await check("click on a line where another implication's hit area overlaps it: the nearer line wins", async () => {
      const pts = (await segmentPointsIn(page, 0, 6)).filter(q => q.x != null && q.clr >= 2.5), bad = [];
      for (const q of pts) { const want = await implText(page, q.i), h = await clickTo(page, q.x, q.y, want);
        if (h !== want) bad.push(`${want} [${q.seg}], another line ${q.clr.toFixed(1)} px away, opened ${h}`); }
      if (bad.length) throw new Error(`${bad.length} of ${pts.length} clicks: ` + bad.slice(0, 3).join("; "));
      return pts.length ? pts.length + " segments clicked within 6 px of another implication's line" : "no two lines that close in this drawing"; });
    await check("click every ∧ junction", async () => {
      const js = await page.evaluate(() => [...document.querySelectorAll("#world .junction")].map(j => { const r = j.getBoundingClientRect(); return { i: +j.dataset.i, x: r.x + r.width / 2, y: r.y + r.height / 2 }; }));
      if (!js.length) return "no conjunctive implication drawn";
      for (const j of js) { const want = await implText(page, j.i), h = await clickTo(page, j.x, j.y, want); if (h !== want) throw new Error(`junction of ${want} opened ${h}`); }
      return js.length + " junctions"; });
    for (const conj of [false, true]) await check(`${conj ? "a conjunctive" : "a single-premise"} implication's panel: witness, under, premises`, async () => {
      const i = await page.evaluate(c => { const I = DATA.ladder.implies, ok = e => (e.from.length > 1) === c;
        const j = I.findIndex(e => ok(e) && e.under); return j >= 0 ? j : I.findIndex(ok); }, conj);
      if (i < 0) return "none in the ladder";
      const q = (await segmentPointsIn(page, OFF, Infinity)).filter(q => q.i === i && q.x != null).sort((a, b) => b.clr - a.clr)[0], want = await implText(page, i);
      if (!q) throw new Error("no clear point to click on " + want);
      const h = await clickTo(page, q.x, q.y, want); if (h !== want) throw new Error("panel shows " + h);
      if (conj) { await page.mouse.move(q.x, q.y);   // one segment hovered: the whole implication lights up, nothing else
        const lit = await page.evaluate(i => [...document.querySelectorAll("#world .hov")].map(n => +n.dataset.i === i ? 1 : 0), i);
        const all = await page.evaluate(i => document.querySelectorAll(`#world .edge[data-i="${i}"], #world .junction[data-i="${i}"]`).length, i);
        if (lit.length !== all || lit.includes(0)) throw new Error(`hovering one segment lit ${lit.length} element(s), ${all} expected`);
        await page.mouse.move(2, 2); return want + ": " + await edgePanel(page) + `; hovering one segment lit its ${all - 1} segments and its junction`; }
      return want + ": " + await edgePanel(page); });
    await check("click a nesting, then a transfer along it", async () => {
      const X = await page.evaluate(() => DATA.ladder.props.find(p => (DATA.ladder.along[p.id] || []).length)?.id);
      if (!X) return "no transfer recorded";
      await page.keyboard.press("Escape"); await page.click("#zfit");
      await page.locator(`#world .node[data-id="${X}"]`).click();
      if (await toH2(page, X) !== X) throw new Error("the nesting's panel did not open");
      const b = page.locator('#panel button[data-go^="#/ladder/transfer/"]').first();
      const k = +(await b.getAttribute("data-go")).split("/").pop(), want = await page.evaluate(k => transferTitle(DATA.ladder.transfers[k]), k);
      await b.click(); const h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      return X + " -> " + await transferPanel(page); });
    await check("pairs view, click a classified cell", async () => {
      await page.click("#m-pairs");
      const before = await panelH2(page);
      await page.locator("#matrix td button.m-implied, #matrix td button.m-implied-standing").first().click();
      const h = await nextH2(page, before); if (!/⇒|⇏/.test(h)) throw new Error("panel shows " + h);
      out.matrixCells = await page.locator("#matrix table:not(.ttab) td button:not(.m-diag)").count();
      const within = await page.evaluate(() => DATA.ladder.summary.within);
      if (out.matrixCells !== within) throw new Error(`${out.matrixCells} cells drawn, tools/ladder.py counts ${within} pairs within one sort`);
      return h + ` (${out.matrixCells} cells, the ${within} pairs within one sort)`; });
    await check("pairs view, click a pair refuted by a counterexample with a conjunctive `from`", async () => {
      const q = await page.evaluate(() => { for (const [k, v] of Object.entries(DATA.ladder.pairs)) if (v.c === "fails" && DATA.ladder.fails[v.f].from.length > 1) { const [a, b] = k.split("|"); return {a, b, f:DATA.ladder.fails[v.f]}; } return null; });
      if (!q) return "no such counterexample";
      await page.locator(`#matrix td button[data-go="#/ladder/pair/${encodeURIComponent(q.a)}/${encodeURIComponent(q.b)}"]`).click();
      const want = `${q.a} ⇏ ${q.b}`, h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      const txt = await section(page, "Counterexample");
      const ids = await page.evaluate(() => { const h = [...document.querySelectorAll("#panel h3")].find(h => h.textContent.trim() === "Counterexample"); return [...h.parentElement.querySelector("li").querySelectorAll(".pl")].map(b => b.textContent); });
      if (!txt || !txt.includes(q.f.witness)) throw new Error("no witness " + q.f.witness);
      if (ids.join("|") !== [...q.f.from, q.f.to].join("|")) throw new Error("the counterexample lists " + ids.join(", "));
      return `${want}: ${q.f.witness}, a space with ${q.f.from.join(" ∧ ")} and without ${q.f.to}`; });
    await check("pairs view, an open pair shows its note", async () => {
      const c = page.locator("#matrix td button.m-open").first(); if (!(await c.count())) return "no open pair";
      const [, , , a, b] = decodeURIComponent(await c.getAttribute("data-go")).split("/"); await c.click();
      const want = `${a} ? ${b}`, h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      const note = await page.evaluate(([a, b]) => DATA.ladder.open.find(o => o.from === a && o.to === b).note, [a, b]);
      const txt = await section(page, "Recorded open"); if (!txt || !txt.includes(note)) throw new Error("the note is not shown");
      return `${want}: ${note.length} characters of note`; });
    await check("pairs view, click a transfer cell refuted by a counterexample", async () => {
      const c = page.locator("#ttab button.t-no:not(.thr)").first(); if (!(await c.count())) return "no counterexample in the transfer table";
      const k = +(await c.getAttribute("data-go")).split("/").pop(), want = await page.evaluate(k => transferTitle(DATA.ladder.transfers[k]), k);
      await c.click(); const h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      out.transferCells = await page.locator("#ttab td button").count();
      return await transferPanel(page) + ` (${out.transferCells} filled cells)`; });
    await check("a conditional transfer (a witness with `under`) is shown as conditional, in its panel and its cell", async () => {
      const k = await page.evaluate(() => DATA.ladder.transfers.findIndex(t => t.cond));
      if (k < 0) return absent("conditional", "no conditional transfer recorded");
      const t = await page.evaluate(k => DATA.ladder.transfers[k], k);
      if (t.kind !== "witness" || !t.under) throw new Error("DATA calls transfer " + k + " conditional without a witness and `under`");
      const cell = await page.evaluate(n => [...document.querySelectorAll("#ttab td button")].filter(b => b.title.includes(n + " (conditional")).length, t.name);
      if (!cell) throw new Error("no transfer cell's title calls " + t.name + " conditional");
      await page.evaluate(k => { location.hash = "#/ladder/transfer/" + k; }, k);
      const want = await page.evaluate(k => transferTitle(DATA.ladder.transfers[k]), k), h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      const chips = await page.evaluate(() => [...document.querySelectorAll("#panel .chips")[0].querySelectorAll(".chip")].map(c => c.innerText));
      if (!chips.includes("conditional")) throw new Error("chips " + chips.join(", "));
      const u = await section(page, "under");
      if (!u || !u.includes(t.under) || !/conditional/.test(u) || !/does not apply it/.test(u)) throw new Error("the under section does not say it is conditional and not applied");
      return `${await transferPanel(page)}; conditional (${t.under}); ${cell} cell(s) say so`; });
    await check("an ill-typed pair says so", async () => {
      const q = await page.evaluate(() => { const k = Object.keys(DATA.ladder.pairs).find(k => DATA.ladder.pairs[k].c === "ill-typed"); return k ? k.split("|") : null; });
      if (!q) return "no two sorts";
      await page.evaluate(([a, b]) => { location.hash = `#/ladder/pair/${encodeURIComponent(a)}/${encodeURIComponent(b)}`; }, q);
      const want = `${q[0]} × ${q[1]}`, h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      const chip = await page.locator("#panel .chips .chip").first().innerText(); if (!/ill-typed/.test(chip)) throw new Error("chip " + chip);
      return want; });
    await check("the matrix's cells and key against tools/ladder.py's summary: classified, implied under standing only, refuted off the ambient only", async () => {
      const r = await page.evaluate(() => {
        const L = DATA.ladder, S = L.summary, bad = [];
        const cells = c => document.querySelectorAll(`#matrix table:not(.ttab) td button.m-${c}`).length;
        const key = c => { const el = document.querySelector(`#matrix .mkey span[data-cls="${c}"]`), m = el && el.innerText.match(/\((\d+)\)\s*$/); return m ? +m[1] : null; };
        const pairsOf = c => Object.values(L.pairs).filter(v => v.c === c).length;
        const want = { classified: S.classified, "implied-standing": S.implied_standing, "fails-off": S.fails_off };
        const got = { classified: L.classifiedAs.reduce((n, c) => n + cells(c), 0), "implied-standing": cells("implied-standing"), "fails-off": cells("fails-off") };
        for (const k of Object.keys(want)) if (got[k] !== want[k]) bad.push(`${got[k]} ${k} cells drawn, the summary says ${want[k]}`);
        for (const c of ["implied-standing", "fails-off"]) {
          if (key(c) !== want[c]) bad.push(`the key says ${key(c)} ${c}, the summary ${want[c]}`);
          if (pairsOf(c) !== want[c]) bad.push(`${pairsOf(c)} ${c} pairs in DATA, the summary says ${want[c]}`); }
        if (FAIL.has("fails-off") || L.classifiedAs.includes("fails-off")) bad.push("fails-off is read as a refutation on ETT's spacetimes");
        // the counterexamples shown for a pair: on the ambient for fails (those off it apart), off it for fails-off
        for (const [k, v] of Object.entries(L.pairs)) {
          if (v.c !== "fails" && v.c !== "fails-off") continue;
          const on = v.c === "fails";
          if ([v.f, ...v.also].some(i => L.fails[i].onAmbient !== on)) bad.push(`${k} (${v.c}) shows a counterexample ${on ? "off" : "on"} the ambient`);
          if ((v.off || []).some(i => L.fails[i].onAmbient !== false)) bad.push(`${k} lists a counterexample on the ambient as off it`);
          if (!on && !(v.s && v.s.length)) bad.push(`${k} (fails-off) names no space`); }
        return { bad, got };
      });
      if (r.bad.length) throw new Error(r.bad.slice(0, 3).join("; ") + (r.bad.length > 3 ? "; …" : ""));
      return `${r.got.classified} classified, ${r.got["implied-standing"]} implied under standing only, ${r.got["fails-off"]} refuted off the ambient only: cells, key and DATA agree with the summary`; });
    await check("pairs view, a pair refuted only off ETT's spacetimes names its spaces", async () => {
      const c = page.locator("#matrix td button.m-fails-off").first();
      if (!(await c.count())) return `no pair refuted off the ambient only (tools/ladder.py summary: ${await page.evaluate(() => DATA.ladder.summary.fails_off)})`;
      const [, , , a, b] = decodeURIComponent(await c.getAttribute("data-go")).split("/");
      const q = await page.evaluate(([a, b]) => { const v = DATA.ladder.pairs[a + "|" + b]; return { on: onSpaces(v.s), w: DATA.ladder.fails[v.f].witness }; }, [a, b]);
      if (!(await c.getAttribute("title")).includes(q.on)) throw new Error("the cell's title does not say " + q.on);
      await c.click();
      const want = `${a} ⇏ ${b}`, h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      const chip = await page.locator("#panel .chips .chip").first().innerText(); if (!chip.includes(q.on)) throw new Error("chip " + chip);
      const txt = await section(page, "Counterexample off ETT's spacetimes");
      if (!txt || !txt.includes(q.w)) throw new Error("no counterexample " + q.w);
      if (!txt.includes("not one of ETT's spacetimes")) throw new Error("its space is not said to be off ETT's spacetimes");
      await page.evaluate(a => { location.hash = "#/ladder/p/" + encodeURIComponent(a); }, a);
      if (await toH2(page, a) !== a) throw new Error("the property's panel did not open");
      const fo = await page.evaluate(() => [...document.querySelectorAll("#panel .pl.fo")].map(x => x.textContent));
      if (!fo.includes(b)) throw new Error(`the panel of ${a} does not list ${b} as refuted only off ETT's spacetimes`);
      return `${want}: ${chip}; ${q.w}; listed apart in the panel of ${a}`; });
    await check("pairs view, a pair refuted on ETT's spacetimes and off them lists the latter apart", async () => {
      const q = await page.evaluate(() => { for (const [k, v] of Object.entries(DATA.ladder.pairs)) if (v.c === "fails" && (v.off || []).length) { const [a, b] = k.split("|"); return { a, b, on: DATA.ladder.fails[v.f].witness, off: v.off.map(i => DATA.ladder.fails[i].witness) }; } return null; });
      if (!q) return "no counterexample off the ambient refutes a pair refuted on it";
      await page.evaluate(([a, b]) => { location.hash = `#/ladder/pair/${encodeURIComponent(a)}/${encodeURIComponent(b)}`; }, [q.a, q.b]);
      const want = `${q.a} ⇏ ${q.b}`, h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      const chip = await page.locator("#panel .chips .chip").first().innerText(); if (!/on ETT's spacetimes/.test(chip)) throw new Error("chip " + chip);
      const main = await page.evaluate(() => { const h = [...document.querySelectorAll("#panel h3")].find(h => h.textContent.trim() === "Counterexample"); return h ? h.parentElement.querySelector(".mono").textContent : null; });
      if (main !== q.on) throw new Error("the counterexample shown is " + main);
      const txt = await section(page, "Also refuted off ETT's spacetimes");
      if (!txt || q.off.some(w => !txt.includes(w))) throw new Error("the counterexamples off the ambient are not listed apart");
      return `${want}: ${chip}, shown ${q.on}; off ETT's spacetimes ${q.off.join(", ")}`; });
    await check("a pair implied through a fact names the fact (property, witness); the property lists it; the overview counts the facts", async () => {
      const q = await page.evaluate(() => { for (const [k, v] of Object.entries(DATA.ladder.pairs)) if (IMPL.has(v.c) && (v.fx || []).length) { const [a, b] = k.split("|"); return { a, b, d: v.d.length, fx: v.fx.map(j => DATA.ladder.facts[j]) }; } return null; });
      const n = await page.evaluate(() => (DATA.ladder.facts || []).length);
      if (!q) return absent("fact", `no pair implied through a fact (${n} fact(s))`);
      await page.evaluate(([a, b]) => { location.hash = `#/ladder/pair/${encodeURIComponent(a)}/${encodeURIComponent(b)}`; }, [q.a, q.b]);
      const want = `${q.a} ⇒ ${q.b}`, h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      const txt = await section(page, "Derivation");
      if (!txt) throw new Error("no derivation section");
      for (const x of q.fx) if (!txt.includes(x.property) || !txt.includes(x.witness)) throw new Error(`the derivation does not name the fact ${x.property} (${x.witness})`);
      if (/coincide/.test(txt)) throw new Error("the derivation says the two properties coincide");
      if (!q.d && !/through a fact/.test(txt)) throw new Error("a derivation by a fact alone does not say so");
      const p = q.fx[0].property;
      await page.evaluate(p => { location.hash = "#/ladder/p/" + encodeURIComponent(p); }, p);
      if (await toH2(page, p) !== p) throw new Error("the property's panel did not open");
      const own = await section(page, "Holds outright");
      if (!own || !own.includes(q.fx[0].witness)) throw new Error(`the panel of ${p} does not list its fact`);
      await page.evaluate(() => { location.hash = "#/ladder"; });
      await page.waitForFunction(() => !document.querySelector("#panel h2.mono"), null, { timeout: 2000 });
      const shown = await page.evaluate(() => { const d = [...document.querySelectorAll("#panel .stat div")].find(d => /^facts/.test(d.querySelector("span").innerText)); return d ? +d.querySelector("b").innerText : null; });
      if (shown !== n) throw new Error(`the overview counts ${shown} facts, DATA has ${n}`);
      return `${want} through ${q.fx.map(x => x.property + " (" + x.witness + ")").join(", ")}${q.d ? " and " + q.d + " edge(s)" : ", no edge"}; listed at ${p}; ${n} fact(s) counted`; });
    await check("a pair refuted only by a counterexample read backwards shows each backward step", async () => {
      const q = await page.evaluate(() => { for (const [k, v] of Object.entries(DATA.ladder.pairs)) if (v.bw) { const [a, b] = k.split("|"), f = DATA.ladder.fails[v.f], L = f.back[b];
        return { a, b, w: f.witness, to: f.to, r: L.r, steps: L.bk.map(s => ({ e: s.e, x: s.x, impl: DATA.ladder.implies[s.e].from.join(" ∧ ") + " ⇒ " + DATA.ladder.implies[s.e].to })) }; } return null; });
      if (!q) return absent("backward", "no pair is refuted only by a counterexample read backwards on this ladder");
      await page.evaluate(([a, b]) => { location.hash = `#/ladder/pair/${encodeURIComponent(a)}/${encodeURIComponent(b)}`; }, [q.a, q.b]);
      const want = `${q.a} ⇏ ${q.b}`, h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      const txt = await section(page, "So it lacks");
      if (!txt || !/read backwards/i.test(txt)) throw new Error("the lack is not said to be read backwards");
      const got = await page.evaluate(() => [...document.querySelectorAll("#panel li.back-step")].map(li => ({ e: +li.dataset.e, x: li.dataset.x, btn: !!li.querySelector(`button[data-go="#/ladder/edge/${li.dataset.e}"]`) })));
      if (got.length !== q.steps.length) throw new Error(`${got.length} backward step(s) shown, ${q.steps.length} in DATA`);
      q.steps.forEach((s, i) => { if (got[i].e !== s.e || got[i].x !== s.x || !got[i].btn) throw new Error(`step ${i + 1} shows ${JSON.stringify(got[i])}, DATA ${JSON.stringify(s)}`); });
      const chip = await page.evaluate(() => [...document.querySelector("#panel ul.wit li").querySelectorAll(".chip")].map(c => c.innerText));
      if (!chip.some(c => /read backwards/.test(c))) throw new Error("the counterexample's item does not say it is read backwards");
      const b0 = page.locator(`#panel li.back-step button[data-go="#/ladder/edge/${q.steps[0].e}"]`).first();
      await b0.click(); const h2 = await toH2(page, q.steps[0].impl); if (h2 !== q.steps[0].impl) throw new Error("the step's implication opened " + h2);
      return `${want}: ${q.w} (without ${q.to}) read backwards through ${q.steps.map(s => s.impl + " (lacks " + s.x + ")").join(", then ")}${q.r !== q.b ? "; " + q.b + " implies " + q.r : ""}`; });
    await check("a counterexample read backwards lists each backward lack with its implications", async () => {
      const q = await page.evaluate(() => { for (const [k, v] of Object.entries(DATA.ladder.pairs)) { if (v.c !== "fails") continue; const f = DATA.ladder.fails[v.f], ys = Object.keys(f.back || {});
        if (ys.length) { const [a, b] = k.split("|"); return { a, b, w: f.witness, ys, es: ys.map(y => f.back[y].bk.map(s => s.e)) }; } } return null; });
      if (!q) return absent("reads-back", "no counterexample shown for a pair is read backwards");
      await page.evaluate(([a, b]) => { location.hash = `#/ladder/pair/${encodeURIComponent(a)}/${encodeURIComponent(b)}`; }, [q.a, q.b]);
      const want = `${q.a} ⇏ ${q.b}`, h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      await page.locator("#panel details summary", { hasText: "What tools/ladder.py reads off it" }).click();
      const got = await page.evaluate(() => [...document.querySelectorAll("#panel .reads-back li[data-y]")].map(li => ({ y: li.dataset.y, es: [...li.querySelectorAll('button[data-go^="#/ladder/edge/"]')].map(b => +b.dataset.go.split("/").pop()), vis: li.getBoundingClientRect().height > 0 })));
      if (got.map(g => g.y).join("|") !== q.ys.join("|")) throw new Error("lists " + got.map(g => g.y).join(", ") + ", DATA " + q.ys.join(", "));
      got.forEach((g, i) => { if (!g.vis) throw new Error(g.y + " is not shown once the details open"); if (g.es.slice().sort().join() !== q.es[i].slice().sort().join()) throw new Error(`${g.y} names edges ${g.es}, DATA ${q.es[i]}`); });
      return `${want}: ${q.w} lacks ${q.ys.length} read backwards (${q.ys.join(", ")}), each with its implications`; });
    await page.click("#m-graph");
    await check("theme toggle: dark, then light, then back to auto", async () => {
      const bg = () => page.evaluate(() => getComputedStyle(document.documentElement).getPropertyValue("--bg").trim());
      const seen = [];
      for (let i = 0; i < 3; i++) { await page.click("#theme"); seen.push([await page.evaluate(() => document.documentElement.dataset.theme || "auto"), await bg()]); }
      const d = seen.find(x => x[0] === "dark"), l = seen.find(x => x[0] === "light");
      if (!d || !l || d[1] === l[1]) throw new Error("themes " + JSON.stringify(seen));
      if (seen[2][0] !== "auto") throw new Error("does not return to auto");
      return seen.map(x => x.join(" ")).join(", "); });
    await check("binders tab, click a row", async () => {
      await page.click("#tab-binders");
      const row = page.locator(".brow[data-go]").filter({ has: page.locator(".pl[data-go^='#/ladder/p/']") }).first();
      const lab = await row.getAttribute("data-go"), before = await panelH2(page);
      await row.click();
      const h = await nextH2(page, before); if (!(await page.locator("#panel .chips .mono").first().innerText()).length) throw new Error("no row label");
      const typeset = await page.waitForSelector("#tex mjx-container", { timeout: 15000 }).then(() => "MathJax typeset", () => "no MathJax in the statement");
      out.rowsDrawn = await page.locator(".brow[data-go]").count();
      return decodeURIComponent(lab) + " -> " + h + " (" + typeset + ")"; });
    await check("binder row: follow a ladder link", async () => {
      const b = page.locator("#panel .pl[data-go^='#/ladder/p/']").first();
      if (!(await b.count())) return "no ladder link in this row";
      const id = (await b.innerText()).trim(), before = await panelH2(page); await b.click();
      const h = await nextH2(page, before); if (h !== id) throw new Error("panel shows " + h); return h; });
    await check("binders tab: the violations shown are DATA's; click a row with an edge id: a link to its panel, not a ghost, not 'not a ladder property'", async () => {
      await page.click("#tab-binders");
      const nb = await page.evaluate(() => [DATA.binders.reduce((n, B) => n + B.errors.length, 0), document.querySelectorAll("#v-binders .banner li").length]);
      if (nb[0] !== nb[1]) throw new Error(`${nb[1]} violation(s) in the banner, ${nb[0]} in DATA`);
      const row = page.locator(".brow[data-go]").filter({ has: page.locator(".pl.eh") }).first();
      if (!(await row.count())) return absent("binder-eh", "no binder row uses an edge hypothesis");
      const go = decodeURIComponent(await row.getAttribute("data-go")), [, , slug, label] = go.split("/");
      const ghosts = await row.evaluate(el => { const E = new Set((DATA.ladder.edges || []).map(e => e.id)); return [...el.querySelectorAll(".pl.ghost")].map(g => g.textContent).filter(t => E.has(t)); });
      if (ghosts.length) throw new Error("the row draws edge ids as ghosts: " + ghosts.join(", "));
      const before = await panelH2(page); await row.click(); await nextH2(page, before);
      const r = await page.evaluate(([slug, label]) => { const B = DATA.binders.find(b => b.slug === slug), x = B.rows.find(r => r.label === label), E = new Set((DATA.ladder.edges || []).map(e => e.id));
        const ids = [...new Set([...x.loc, ...x.open, ...x.geo.flatMap(g => g.proves)])].filter(i => E.has(i)), P = document.querySelector("#panel");
        const linked = new Set([...P.querySelectorAll('.pl.eh[data-go^="#/ladder/eh/"]')].map(b => decodeURIComponent(b.dataset.go.split("/").pop())));
        return { ids, missing: ids.filter(i => !linked.has(i)), ghost: [...P.querySelectorAll(".pl.ghost")].map(g => g.textContent).filter(t => E.has(t)), said: /not a ladder property/.test(P.innerText) }; }, [slug, label]);
      if (r.missing.length) throw new Error("the row's panel does not link " + r.missing.join(", "));
      if (r.ghost.length) throw new Error("the row's panel draws as ghosts " + r.ghost.join(", "));
      if (r.said) throw new Error("the row's panel says 'not a ladder property'");
      const b = page.locator("#panel .pl.eh").first(), id = (await b.innerText()).trim(); await b.click();
      if (await toH2(page, id) !== id) throw new Error("the edge id opened " + await panelH2(page));
      return `${slug} ${label}: ${r.ids.join(", ")} linked; -> ${id}`; });
    await check("roadmap tab, click a target", async () => {
      await page.click("#tab-roadmap");
      const c = page.locator(".tcard").first(); const id = decodeURIComponent((await c.getAttribute("data-go")).split("/").pop());
      const before = await panelH2(page); await c.click(); await nextH2(page, before); const chips = await page.locator("#panel .chips .mono").first().innerText();
      out.cardsDrawn = await page.locator(".tcard").count();
      if (chips !== id) throw new Error("panel shows " + chips); return id; });
  }));
  results.push(await run(browser, { viewport: { width: 390, height: 844 }, colorScheme: "dark", isMobile: true, hasTouch: true }, "phone-dark", async (page, check) => {
    await check("phone: tap a property", async () => {
      const id = await page.evaluate(() => DATA.ladder.props[0].id);
      const before = await panelH2(page);
      await page.evaluate(i => { location.hash = "#/ladder/p/" + encodeURIComponent(i); }, id);
      const h = await nextH2(page, before); if (h !== id) throw new Error("panel shows " + h); return h; });
    await check("phone: tap an implication beside its line", async () => {
      const q = (await segmentPointsIn(page, OFF, Infinity)).filter(q => q.x != null && q.clr >= OFF + 3);
      const n = await page.evaluate(() => DATA.ladder.implies.map(e => e.from.length > 1));
      const pick = q.filter(x => n[x.i]).sort((a, b) => b.clr - a.clr)[0] || q.sort((a, b) => b.clr - a.clr)[0];
      if (!pick) throw new Error("no implication drawn in view");
      const want = await implText(page, pick.i), h = await clickTo(page, pick.x, pick.y, want, true);
      if (h !== want) throw new Error(`tap on ${want} [${pick.seg}] opened ${h}`);
      return want + " [" + pick.seg + "]: " + await edgePanel(page); });
    await check("phone: open a nesting, tap a transfer", async () => {
      const X = await page.evaluate(() => DATA.ladder.props.find(p => (DATA.ladder.along[p.id] || []).length)?.id);
      if (!X) return "no transfer recorded";
      await page.evaluate(x => { location.hash = "#/ladder/p/" + encodeURIComponent(x); }, X);
      if (await toH2(page, X) !== X) throw new Error("the nesting's panel did not open");
      const b = page.locator('#panel button[data-go^="#/ladder/transfer/"]').last();
      await b.scrollIntoViewIfNeeded();
      const k = +(await b.getAttribute("data-go")).split("/").pop(), want = await page.evaluate(k => transferTitle(DATA.ladder.transfers[k]), k);
      const r = await b.boundingBox(); await page.touchscreen.tap(r.x + r.width / 2, r.y + r.height / 2);
      const h = await toH2(page, want); if (h !== want) throw new Error("panel shows " + h);
      return await transferPanel(page); });
    await check("phone: pairs view and its transfer table, no horizontal overflow", async () => {
      await page.click("#m-pairs"); await page.waitForSelector("#ttab", { timeout: 3000 }).catch(() => {});
      const w = await page.evaluate(() => [document.documentElement.scrollWidth, innerWidth, !!document.querySelector("#ttab")]);
      await page.click("#m-graph");
      if (w[0] > w[1] + 1) throw new Error("page is " + w[0] + "px wide at " + w[1]); return `${w[0]}/${w[1]}${w[2] ? ", transfer table drawn" : ""}`; });
    await check("phone: binders, open a row", async () => {
      await page.click("#tab-binders"); const before = await panelH2(page); await page.locator(".brow[data-go]").nth(1).click();
      const h = await nextH2(page, before); if (h === before) throw new Error("panel did not change"); return h; });
    await check("phone: open an edge hypothesis, no horizontal overflow", async () => {
      const id = await page.evaluate(() => (DATA.ladder.edges || [])[0]?.id);
      if (!id) return "no [[edge_hypothesis]] in the ladder";
      await page.evaluate(i => { location.hash = "#/ladder/eh/" + encodeURIComponent(i); }, id);
      if (await toH2(page, id) !== id) throw new Error("panel shows " + await panelH2(page));
      const said = await ehPanel(page, id), w = await page.evaluate(() => [document.documentElement.scrollWidth, innerWidth]);
      if (w[0] > w[1] + 1) throw new Error("page is " + w[0] + "px wide at " + w[1]); return said + ` (${w.join("/")})`; });
    await check("phone: a one-sided property's time-reversal line, no horizontal overflow", async () => {
      const id = await page.evaluate(() => (DATA.ladder.props.find(p => p.dual && p.dual.introduces) || DATA.ladder.props.find(p => p.dual) || {}).id);
      if (!id) return absent("dual", "no property carries a dual key");
      await page.evaluate(i => { location.hash = "#/ladder/p/" + encodeURIComponent(i); }, id);
      if (await toH2(page, id) !== id) throw new Error("panel shows " + await panelH2(page));
      const r = await page.evaluate(() => { const tr = document.querySelector("#panel .tr"); return { side: tr && tr.dataset.side, w: [document.documentElement.scrollWidth, innerWidth] }; });
      if (!r.side) throw new Error("no time-reversal section");
      if (r.w[0] > r.w[1] + 1) throw new Error("page is " + r.w[0] + "px wide at " + r.w[1]); return `${id} (${r.side}-sided line), ${r.w.join("/")}`; });
    await check("phone: no horizontal overflow", async () => {
      const w = await page.evaluate(() => [document.documentElement.scrollWidth, innerWidth]);
      if (w[0] > w[1] + 1) throw new Error("page is " + w[0] + "px wide at " + w[1]); return w.join("/"); });
  }));
  await browser.close();
  let bad = 0;
  for (const r of results) {
    console.log(`[${r.label}] page errors: ${r.pageErrors.length}; console errors: ${r.consoleErrors.length}; failed requests: ${r.failedRequests.length}`);
    if (r.counts) console.log("  read from the page: " + JSON.stringify(r.counts) + (r.matrixCells != null ? ` matrixCells=${r.matrixCells}` : "") + (r.transferCells != null ? ` transferCells=${r.transferCells}` : "") + (r.rowsDrawn != null ? ` rowsDrawn=${r.rowsDrawn}` : "") + (r.cardsDrawn != null ? ` cardsDrawn=${r.cardsDrawn}` : ""));
    for (const [w, s, v] of r.checks) console.log(`  ${s === "ok" ? "ok  " : "FAIL"} ${w}: ${v}`);
    for (const e of r.pageErrors) console.log("  page error: " + e);
    for (const e of r.consoleErrors) console.log("  console error: " + e);
    for (const e of r.failedRequests) console.log("  failed request: " + e);
    bad += r.pageErrors.length + r.checks.filter(c => c[1] !== "ok").length;
  }
  const total = results.reduce((a, r) => a + r.pageErrors.length, 0);
  console.log(`blueprint smoke: ${total} page error(s)` + (bad - total ? `, ${bad - total} failed check(s)` : ""));
  process.exit(bad ? 1 : 0);
})().catch(e => { console.error(e); process.exit(2); });
