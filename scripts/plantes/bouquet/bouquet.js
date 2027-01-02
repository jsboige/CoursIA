// Le bouquet d'une serie, sur toute une largeur.
// Une serie = un bouquet ; une sous-serie = une plante, avec son espece (teinte, feuillage) et son port ; un numero du
// parcours = une touffe ; une accretion = un rejet de cette touffe ; un carnet = une fleur, dont la forme dit le langage.
// Ce qui nourrit la serie sans etre un carnet est feuillage : une feuille par fichier de soutien, une penne de fougere
// par module d'un projet Lean.
//
// Rien n'est place a la main. Chaque touffe, dans l'ordre des naissances, cherche dans la silhouette un vide a sa
// taille a portee de sa propre plante, et y pousse une branche ; cette branche porte les suivantes. C'est le procede de
// florilegium (Kevin Raymond) ; l'irregularite vient des donnees.
import { brush, color, leaf, sprig, geom as G, tune, Painter, Rng } from "../node_modules/@alpaca-software/web-flora/dist/engine/index.js";
import { toDisplayList, WebGLRenderer, drawCanvas2D } from "../node_modules/@alpaca-software/web-flora/dist/index.js";
import { TIGES, LIEN, verdure, fleurir, FORMES } from "../especes.js";
const PI = Math.PI, TAU = 2 * PI;

const d = await (await fetch(new URLSearchParams(location.search).get("plan"))).json();
const { W, H } = d, P = ([x, y]) => [x, H - y];          // la page descend, le moteur monte
const rng = new Rng(d.graine), LIEN_XY = d.lien, FOYER = [d.lien[0], d.foyer ?? 600];
const toile = () => new Painter({ width: W, height: H, palette: { ...tune.PALETTE, leaves: "blue-grey", leaflets: TIGES, stems: TIGES, sprays: TIGES }, paper: undefined });
const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]), cap = (a, b) => Math.atan2(b[1] - a[1], b[0] - a[0]);
const ecart = (a, b) => Math.atan2(Math.sin(a - b), Math.cos(a - b));
const courbe = (p, c0, q, c1, k = 0.4, n) => G.link(P(p), -c0, P(q), -c1, k, n).map(P);
const carnetsDe = (l) => [...l.carnets, ...l.rejets.flatMap((x) => x.carnets)];

// 1. Les touffes, dans leur repere : la hampe arrive par -x, sa fleur de tete est a l'origine.
const E = d.echelle ?? 1;
function touffe(l, R, q) {
  const tete = R * (1.32 + 0.13 * Math.min(5, l.rejets.length)), jumelle = R * 0.88, rejet = R * 0.66;
  const grappe = (carnets, [x, y], an, R0, R1) => carnets.map((cn, j) => {
    const u = [0, 1, -1, 2, -2][j] ?? 0, e = j ? R0 + 1.12 * R1 : 0, lat = u * e, rec = -Math.abs(u) * e * q.range(0.35, 0.75);
    return { cn, R: (j ? R1 : R0) * q.range(0.9, 1.1), x: x + Math.cos(an) * rec - Math.sin(an) * lat, y: y + Math.sin(an) * rec + Math.cos(an) * lat };
  });
  const cote = q.chance(0.5) ? 1 : -1;
  return {
    l, q, fl: grappe(l.carnets, [0, 0], q.jit(0.35), tete, jumelle),
    rejets: l.rejets.map((rj, m) => {
      const sens = (m % 2 ? -1 : 1) * cote, an = sens * (0.75 + 0.45 * (m >> 1) + q.jit(0.12)), lg = tete + R * (2.5 + 0.5 * (m >> 1)) * q.range(0.9, 1.15);
      return { rj, sens, fl: grappe(rj.carnets, [Math.cos(an) * lg - R * 0.5, Math.sin(an) * lg], an, rejet, rejet * 0.84) };
    }),
  };
}
const toutes = (t) => [...t.fl, ...t.rejets.flatMap((x) => x.fl)];
const deplacer = (t, [x, y], a) => { const c = Math.cos(a), s = Math.sin(a); for (const f of toutes(t)) [f.x, f.y] = [x + f.x * c - f.y * s, y + f.x * s + f.y * c]; };

// 2. Les inflorescences. Le port d'une espece dit combien de numeros se partagent une hampe, et comment.
const PORTS = {
  touffe: { par: 1, batir: ([t]) => ({ long: 0, pieds: [{ t, s: 0, x: 0, y: 0, a: 0 }] }) },
  epi: { par: 11, batir: (ts, R) => { let s = R * 1.4; return { pieds: ts.map((t, i) => { const c = i % 2 ? 1 : -1, pas = { t, s, x: s + R * 1.1, y: c * R * (2.5 - 1.2 * i / ts.length), a: c * 0.9 }; s += R * (1.75 - 0.4 * i / ts.length); return pas; }), long: s }; } },
  ombelle: { par: 10, batir: (ts, R) => ({ long: R * 1.2, pieds: ts.map((t, i) => { const u = ts.length > 1 ? i / (ts.length - 1) - 0.5 : 0, a = u * 2.5, lg = R * (i % 2 ? 7.4 : 5.2); return { t, s: R * 1.2, x: R * 1.2 + Math.cos(a) * lg, y: Math.sin(a) * lg, a }; }) }) },
  corymbe: { par: 7, batir: (ts, R) => ({ long: R * 4, pieds: ts.map((t, i) => { const u = ts.length > 1 ? i / (ts.length - 1) - 0.5 : 0, a = u * 1.9; return { t, s: R * 4 * (1 - 1.5 * Math.abs(u)), x: R * (7.5 - 5 * u * u), y: R * 9.5 * u, a }; }) }) },
};
const plantes = d.branches.map((b, k) => ({ b, k, r: rng.fork("plante" + k), noeuds: [], branches: [] }));
const pousses = [];
for (const p of plantes) {
  const port = PORTS[p.b.port ?? "touffe"], R = 16 * E * (p.b.taille ?? 1), n = Math.ceil(p.b.paliers.length / port.par), par = Math.ceil(p.b.paliers.length / n);
  for (let i = 0; i < n; i++) {
    const ls = p.b.paliers.slice(i * par, (i + 1) * par), q = p.r.fork("pousse" + i), ts = ls.map((l, j) => touffe(l, R * (port.par > 1 ? 0.94 - 0.2 * j / ls.length : 1) * q.range(0.94, 1.08), q.fork("t" + j)));
    const inf = port.batir(ts, R);
    for (const x of inf.pieds) deplacer(x.t, [x.x, x.y], x.a);
    // L'encombrement : un chapelet de disques le long de l'inflorescence.
    const fl = ts.flatMap(toutes), x0 = Math.min(...fl.map((f) => f.x - f.R)), x1 = Math.max(...fl.map((f) => f.x + f.R)), y0 = Math.min(...fl.map((f) => f.y - f.R)), y1 = Math.max(...fl.map((f) => f.y + f.R));
    const h = (y1 - y0) / 2, m = Math.max(1, Math.round((x1 - x0) / (2 * h))), ry = Math.max(h, (x1 - x0) / 2 / m) * 0.9;
    const disques = Array.from({ length: m }, (_, z) => [x0 + (x1 - x0) * (z + 0.5) / m, (y0 + y1) / 2, ry]);
    pousses.push({ p, i, q, ts, fl, disques, t: ls[0].t, centre: [(x0 + x1) / 2, (y0 + y1) / 2], ...inf });
  }
}
pousses.sort((a, b) => a.t - b.t);

// 3. La silhouette : un dome irregulier, assez grand pour tout porter.
const aire = pousses.reduce((a, e) => a + e.disques.reduce((x, z) => x + PI * z[2] ** 2, 0), 0), rs = rng.fork("silhouette");
const ondes = [2, 3, 5].map((n, i) => [n, rs.range(0, TAU), [0.09, 0.1, 0.05][i]]);
let b0 = Math.sqrt(aire / 0.66 / PI / (d.etalement ?? 1.75));
const dedans = ([x, y]) => {
  const dx = (x - FOYER[0]) / (d.etalement ?? 1.75), dy = y - FOYER[1], a = Math.atan2(dy, dx);
  if (y > LIEN_XY[1] - 90 - 0.16 * Math.abs(x - LIEN_XY[0]) || dist([x, y], LIEN_XY) < 250) return false;
  return Math.hypot(dx, dy) < b0 * (1 + ondes.reduce((s, [n, f, e]) => s + e * Math.sin(n * a + f), 0));
};
const plein = [];                                       // ce qui occupe deja le papier : [x, y, rayon]
if (d.titre) for (let x = 0; x <= d.titre[0]; x += 40) plein.push([x, 100, 90]);
const vide = (x, y, liste = plein) => { let m = Math.min(x - 24, y - 24, W - 24 - x, H - 24 - y); for (const o of liste) { const v = Math.hypot(x - o[0], y - o[1]) - o[2]; if (v < m) m = v; } return m; };

// 4. Les pieds des plantes, serres par le lien, puis leur tige maitresse.
function ajouter(p, br) {
  p.branches.push(br); br.p = p; br.enfants = [];
  for (let i = Math.ceil((br.pts.length - 1) * br.nu); i < br.pts.length; i += Math.max(1, Math.round(22 / (br.long / br.pts.length)))) p.noeuds.push({ xy: br.pts[i], a: cap(br.pts[Math.max(0, i - 2)], br.pts[Math.min(br.pts.length - 1, i + 2)]), br, i });
  return br;
}
const longueur = (pts) => pts.reduce((s, q, i) => s + (i ? dist(q, pts[i - 1]) : 0), 0);
plantes.forEach((p, j) => {
  const u = plantes.length > 1 ? (p.b.rang ?? j) / (plantes.length - 1) - 0.5 : 0, a = -PI / 2 + u * 1.75 + p.r.jit(0.1), lg = b0 * p.r.range(0.72, 0.98);
  const pied = [LIEN_XY[0] - u * 210 + p.r.jit(14), H - 34 + p.r.jit(16)], noue = [LIEN_XY[0] - u * 12, LIEN_XY[1]], bout = [noue[0] + Math.cos(a) * lg, noue[1] + Math.sin(a) * lg];
  const bas = courbe(pied, cap(pied, noue) + u * 0.1, noue, -PI / 2 + u * 0.9, 0.4, 24), haut = courbe(noue, -PI / 2 + u * 0.9, bout, a + u * 0.35, 0.4, 60), pts = [...bas, ...haut.slice(1)];
  p.maitresse = ajouter(p, { pts, long: longueur(pts), nu: 0.62, t1: p.b.paliers[0].t - 0.4, racine: true });
});

// 5. La pousse.
const jauge = rng.fork("elan"), lg0 = 420;
for (const e of pousses) {
  const { p, disques } = e, elan = e.long > 100 || jauge.chance(0.2), rayon = Math.max(...disques.map((z) => z[2]));
  const grille = e.q.fork("grille"); let mieux;
  for (let tour = 0; !mieux && tour < 14; tour++) {
    const pas = 30, x0 = grille.range(0, pas), y0 = grille.range(0, pas);
    for (let x = x0; x < W; x += pas) for (let y = y0; y < H; y += pas) {
      if (!dedans([x, y]) || vide(x, y) < rayon * 0.8) continue;
      const bruit = grille.range(0, 110), loin = dist([x, y], FOYER), sortie = cap(LIEN_XY, [x, y]);
      for (const n of p.noeuds) {
        const D = dist(n.xy, [x, y]); if (D < rayon + 16 || D > lg0 + 60 * tour) continue;
        const a = cap(n.xy, [x, y]), vire = Math.abs(ecart(a, n.a)); if (vire > 1.35) continue;
        const note = (elan ? Math.abs(D - 250) * 0.7 - 0.12 * loin : D + 0.22 * loin) + 90 * vire * vire + bruit - (p.b.port === "epi" ? 0.35 * (H - y) : 0);
        if (mieux && note >= mieux.note) continue;
        const dir = Math.atan2(Math.sin(a) + 0.7 * Math.sin(sortie), Math.cos(a) + 0.7 * Math.cos(sortie)), c = Math.cos(dir), s = Math.sin(dir);
        const o = [x - (e.centre[0] * c - e.centre[1] * s), y - (e.centre[0] * s + e.centre[1] * c)];
        const ds = disques.map((z) => [o[0] + z[0] * c - z[1] * s, o[1] + z[0] * s + z[1] * c, z[2]]);
        if (ds.some((z) => vide(z[0], z[1]) < z[2] * 0.8)) continue;
        mieux = { note, n, dir, o, ds };
      }
    }
    if (!mieux) b0 *= 1.05;
  }
  if (!mieux) throw new Error("plus de place pour " + e.ts[0].l.nom);
  const { n, dir, o, ds } = mieux;
  plein.push(...ds);
  for (const t of e.ts) deplacer(t, o, dir);
  const vers = cap(n.xy, o), D = dist(n.xy, o), tige = courbe(n.xy, n.a + ecart(vers, n.a) * 0.55, o, dir, 0.38, Math.max(14, Math.round(D / 7)));
  const fin = e.long ? [o[0] + Math.cos(dir) * e.long, o[1] + Math.sin(dir) * e.long] : null, pts = fin ? [...tige, ...courbe(o, dir, fin, dir + e.q.jit(0.3), 0.4, Math.max(8, Math.round(e.long / 7))).slice(1)] : tige;
  e.br = ajouter(p, { pts, long: longueur(pts), nu: 0.3, parent: n.br, iParent: n.i, hampe: D, e });
  n.br.enfants.push({ i: n.i, br: e.br });
}

// 6. Ecarter les fleurs qui se touchent, en les retenant pres de leur place.
const noeuds = pousses.flatMap((e) => e.fl);
for (const f of noeuds) { f.x0 = f.x; f.y0 = f.y; }
for (let it = 0; it < 300; it++) {
  for (let i = 0; i < noeuds.length; i++) {
    const a = noeuds[i];
    for (let j = i + 1; j < noeuds.length; j++) {
      const b = noeuds[j], dx = b.x - a.x, dy = b.y - a.y, m = (a.R + b.R) * 0.97 + 2; if (Math.abs(dx) > m || Math.abs(dy) > m) continue;
      const D = Math.hypot(dx, dy) || 1e-3; if (D < m) { const v = (m - D) / 2 / D * 0.8; a.x -= dx * v; a.y -= dy * v; b.x += dx * v; b.y += dy * v; }
    }
    a.x += (a.x0 - a.x) * 0.03; a.y += (a.y0 - a.y) * 0.03;
  }
}

// 7. Le temps et l'epaisseur des branches. Une branche atteint une touffe juste avant que sa fleur s'ouvre.
const AV = 0.5, traits = [], feuilles = [], petites = [], fleurs = [], folioles = [], etiquettes = [];
const avance = (pts, t, w) => traits.push({ pts, t, w });
const ligne = (pts, a, b, w = 9) => avance(pts, pts.map((_, z) => a + (b - a) * z / Math.max(1, pts.length - 1)), w);
const ptT = toile(), sr = rng.fork("tiges"), fils = new sprig.Batch();
const charge = (br) => (br.charge ??= (br.e ? br.e.fl.length : 0) + br.enfants.reduce((a, c) => a + charge(c.br), 0));
function dater(br) {
  const n = br.pts.length, t = br.quand = new Array(n);
  const t1 = br.racine ? br.t1 : br.e.t - AV * 0.4, t0 = br.racine ? Math.max(0.1, t1 - 1.2) : Math.max(br.parent.quand[br.iParent], t1 - 0.9);
  const fin = br.e?.long ? Math.max(t1, br.e.ts[br.e.ts.length - 1].l.t - AV) : t1, k = br.e?.long ? br.hampe / br.long : 1;
  for (let i = 0; i < n; i++) { const u = i / (n - 1); t[i] = u <= k ? t0 + (t1 - t0) * u / k : t1 + (fin - t1) * (u - k) / (1 - k); }
  for (const c of br.enfants) { const voulu = c.br.e.t - AV * 0.4 - 0.5; if (t[c.i] > voulu) { const f = Math.max(0.05, voulu) / t[c.i]; for (let i = 0; i <= c.i; i++) t[i] *= f; } }
  for (let i = n - 2; i >= 0; i--) t[i] = Math.min(t[i], t[i + 1] - 1e-3);
  for (const c of br.enfants) dater(c.br);
}
for (const p of plantes) { charge(p.maitresse); dater(p.maitresse); }
const ordre = plantes.flatMap((p) => p.branches);
for (const br of ordre) {
  const n = br.pts.length, apres = new Array(n).fill(br.e ? br.e.fl.length : 0);
  for (const c of br.enfants) for (let i = 0; i <= c.i; i++) apres[i] += charge(c.br);
  const w = (u) => 0.75 + 0.4 * Math.sqrt(apres[Math.min(n - 1, Math.round(u * (n - 1)))]);
  brush.stem(ptT, sr, br.pts.map(P), w, tune.PLANT);
  avance(br.pts, br.quand, 11);
  const q = (br.e?.q ?? br.p.r).fork("folioles"), d0 = br.racine ? 0.66 : 0.25;
  for (let s = d0 * br.long, c = q.chance(0.5) ? 1 : -1; s < br.long * 0.86; s += q.range(34, 60), c = -c) {
    const i = Math.round(s / br.long * (n - 1)), a = cap(br.pts[Math.max(0, i - 1)], br.pts[Math.min(n - 1, i + 1)]) + c * 0.8, lg = q.range(12, 19);
    folioles.push([...P(br.pts[i]), -a, lg]); ligne([br.pts[i], [br.pts[i][0] + Math.cos(a) * lg, br.pts[i][1] + Math.sin(a) * lg]], br.quand[i], br.quand[i] + 0.3);
  }
}
for (const e of pousses) {
  const br = e.br, n = br.pts.length, { b, k } = e.p;
  e.pieds.forEach(({ t, s }) => {
    const q = t.q, f0 = t.fl[0];
    let hampe;
    if (e.long) {                                         // une hampe laterale, depuis l'axe de l'inflorescence
      const i = Math.max(1, Math.min(n - 1, Math.round((br.hampe + Math.max(-br.hampe * 0.5, s)) / br.long * (n - 1)))), a = cap(br.pts[i - 1], br.pts[i]), v = cap(br.pts[i], [f0.x, f0.y]);
      hampe = courbe(br.pts[i], a + ecart(v, a) * 0.45, [f0.x, f0.y], v, 0.38);
      fils.stem(hampe.map(P), 1.35, 0.75); ligne(hampe, t.l.t - AV, t.l.t - 0.02);
    } else {
      hampe = [...br.pts.slice(Math.floor(n * 0.45)), [f0.x, f0.y]];
      const fin = [br.pts[n - 1], [f0.x, f0.y]]; if (dist(...fin) > 3) { fils.stem(G.link(P(fin[0]), -cap(...fin), P(fin[1]), -cap(...fin), 0.4, 8), 1.3, 0.8); ligne(fin, t.l.t - 0.2, t.l.t); }
    }
    const fleurit = (f, nom) => fleurs.push({ x: f.x, y: f.y, R: f.R, t: f.cn.t, langage: f.cn.langage, petale: b.espece, encre: b.encre, r: q.fork(nom), k, touches: f.cn.touches, chemin: f.cn.chemin });
    const pousse = (tige, z, f, ep, av) => {
      const u = Math.min(tige.length - 2, Math.round(z * (tige.length - 1))), a = cap(tige[u], tige[u + 1]), v = cap(tige[u], [f.x, f.y]), g = courbe(tige[u], a + ecart(v, a) * 0.5, [f.x, f.y], v, 0.38);
      fils.stem(g.map(P), ep, 0.8); ligne(g, f.cn.t - av, f.cn.t - 0.02);
      return g;
    };
    t.fl.forEach((f, j) => { if (j) pousse(hampe, 0.6 - 0.08 * j, f, 1.1, 0.45); fleurit(f, "fl" + j); });
    t.rejets.forEach((x, m) => {
      const g = pousse(hampe, Math.max(0.15, 0.7 - 0.1 * m), x.fl[0], 1.15, 0.5);
      x.fl.forEach((f, j) => { if (j) pousse(g, 0.55 - 0.07 * j, f, 0.9, 0.4); fleurit(f, "rejet" + m + "-" + j); });
      const o = g[2], a = cap(g[0], g[4]) + 0.7 * x.sens, lg = q.range(13, 18);
      folioles.push([...P(o), -a, lg]); ligne([o, [o[0] + Math.cos(a) * lg, o[1] + Math.sin(a) * lg]], x.fl[0].cn.t - 0.4, x.fl[0].cn.t);
    });
  });
}

// 8. Le feuillage. Les rameaux feuillus prennent les vides qui restent, jusqu'au-dehors de la silhouette.
const occupe = [...plein.filter((o) => d.titre && o[1] === 100), ...noeuds.map((f) => [f.x, f.y, f.R + 5])];
for (const br of ordre) for (let i = 0; i < br.pts.length; i += 3) occupe.push([...br.pts[i], 3]);
for (let x = 0; x < 900; x += 40) occupe.push([x, H - 100, 75]);
for (let x = W - 1000; x < W; x += 40) occupe.push([x, H - 75, 45]);
for (let u = -1; u <= 1; u += 0.1) occupe.push([LIEN_XY[0] + 130 * u, LIEN_XY[1] + 20, 46]);
const chantiers = plantes.map((p) => ({ p, reste: p.b.rameaux.length, places: [] }));
for (let actif = true; actif;) {                         // chacun son tour, pour qu'aucune plante ne prenne tous les vides
  actif = false;
  for (const c of chantiers) {
    if (c.places.length >= Math.ceil(c.reste / 8)) continue;
    const q = c.p.r.fork("vide" + c.places.length); let mieux;
    for (let x = q.range(40, 70); x < W - 30; x += 30) for (let y = q.range(40, 70); y < LIEN_XY[1] - 40; y += 30) {
      const v = vide(x, y, occupe); if (v < 24) continue;
      for (const n of c.p.noeuds) {
        const D = dist(n.xy, [x, y]); if (D < 80 || D > 270) continue;
        const a = cap(n.xy, [x, y]), vire = Math.abs(ecart(a, n.a)); if (vire > 1.3) continue;
        const note = Math.min(v, 64) - 0.11 * D - 12 * vire + q.range(0, 12); if (mieux && note <= mieux.note) continue;
        const h = courbe(n.xy, n.a + ecart(a, n.a) * 0.5, [x, y], a + ecart(a, n.a) * 0.25, 0.4, 12);
        let libre = true; for (let i = 3; i < 12 && libre; i++) libre = vide(...h[i], occupe) > 7;
        if (libre) mieux = { note, n, a, v, D, xy: [x, y] };
      }
    }
    if (!mieux) { c.reste = 0; continue; }
    c.places.push(mieux); actif = true;
    for (let u = 0.25; u <= 1; u += 0.12) occupe.push([mieux.n.xy[0] + (mieux.xy[0] - mieux.n.xy[0]) * u, mieux.n.xy[1] + (mieux.xy[1] - mieux.n.xy[1]) * u, 30]);
  }
}
for (const { p, places } of chantiers) {
  const ts = p.b.rameaux; if (!ts.length) continue;
  if (!places.length) { console.log("aucun vide pour le feuillage de", p.b.titre); continue; }
  const total = places.reduce((a, x) => a + x.D + x.v * 0.5, 0); let pris = 0;
  places.forEach((x, j) => {
    const q = p.r.fork("rameau" + j), m = j === places.length - 1 ? ts.length - pris : Math.min(ts.length - pris, Math.max(3, Math.round(ts.length * (x.D + x.v * 0.5) / total))); if (m < 1) return;
    const lot = ts.slice(pris, pris + m); pris += m;
    const e = ecart(x.a, x.n.a), bout = [x.xy[0] + Math.cos(x.a) * x.v * 0.4, x.xy[1] + Math.sin(x.a) * x.v * 0.4], h = courbe(x.n.xy, x.n.a + e * 0.5, bout, x.a + e * 0.25, 0.4, 40), L = longueur(h);
    fils.stem(h.map(P), 1.6, 0.7);
    const pied = Math.max(x.n.br.quand[x.n.i], lot[0] - 0.5), lg = Math.max(26, Math.min(54, L / m * 2 + 14)), quand = [];
    lot.forEach((tf, i) => {
      const u = m === 1 ? 1 : 0.26 + 0.74 * i / (m - 1), z = Math.round(u * (h.length - 1)), a = cap(h[Math.max(0, z - 2)], h[Math.min(h.length - 1, z + 1)]), bt = i === m - 1;
      const t = Math.max(tf, pied + 0.25 + 0.5 * u, quand[quand.length - 1]?.[1] ?? 0); quand.push([z, t]);
      petites.push({ encre: p.b.feuillage, genre: "lance", p: P(h[z]), an: -(a + (bt ? 0 : (i % 2 ? 1 : -1) * q.range(0.65, 0.95))), lg: lg * (bt ? 1 : q.range(0.9, 1.12) * (1 - 0.25 * u)), r: q.fork("f" + i), t });
    });
    const jal = [[0, pied], ...quand.map(([z, t]) => [z, t - 0.05])];
    avance(h, h.map((_, z) => { let i = 0; while (i < jal.length - 2 && jal[i + 1][0] < z) i++; return jal[i][1] + (z - jal[i][0]) / ((jal[i + 1][0] - jal[i][0]) || 1) * (jal[i + 1][1] - jal[i][1]); }), 8);
  });
}
// Deux grandes feuilles au pied de chaque plante.
for (const p of plantes) [[0.5, 118], [0.6, 84]].forEach(([u, lg], j) => {
  const br = p.maitresse, i = Math.round(u * (br.pts.length - 1)), c = (j + p.k) % 2 ? 1 : -1;
  feuilles.push({ encre: p.b.feuillage, genre: p.b.feuille ?? "lance", p: P(br.pts[i]), an: -(cap(br.pts[i - 1], br.pts[i + 1]) + c * (0.7 + p.r.jit(0.15))), lg: lg * p.r.range(0.85, 1.15), r: p.r.fork("grande" + j), t: br.quand[i] + 0.25 });
});
// Une fougere par projet Lean, derriere les fleurs.
(d.frondes ?? []).forEach((fr, k) => {
  const r = rng.fork("fronde" + k), pts = courbe(LIEN_XY, fr.depart, fr.bout, fr.arrivee, 0.45, 160), L = longueur(pts), n = fr.pennes.length, paires = Math.ceil(n / 2), nu = fr.nu ?? 0.2, grand = fr.penne ?? 80;
  const quand = (u) => { const i = Math.max(0, Math.min(n - 1, (u - nu) / (1 - nu) * n)), a = fr.pennes[Math.floor(i)], z = fr.pennes[Math.min(n - 1, Math.floor(i) + 1)]; return Math.max(0.4, a + (z - a) * (i % 1)) - 0.35 * (1 - u) - 0.2; };
  const t = pts.map((_, i) => quand(i / 160)); for (let i = t.length - 2; i >= 0; i--) t[i] = Math.min(t[i], t[i + 1] - 2e-3);
  brush.stem(ptT, sr, pts.map(P), (u) => 2.8 - 2 * u, tune.PLANT); avance(pts, t, 9);
  for (let i = 0; i < n; i++) {
    const u = (Math.floor(i / 2) + 0.5) / paires, z = Math.round(160 * (nu + (1 - nu) * u)), cote = i % 2 ? 1 : -1, lg = grand * (0.55 + 0.45 * Math.min(1, u / 0.25)) * (1 - 0.86 * Math.max(0, (u - 0.25) / 0.75) ** 1.25);
    petites.push({ fond: true, encre: fr.encre, genre: "penne", p: P(pts[z]), an: -(cap(pts[Math.max(0, z - 1)], pts[Math.min(160, z + 1)]) + cote * (1.15 - 0.3 * u)), lg: Math.max(12, lg * r.range(0.94, 1.06)), cote, r: r.fork("p" + i), t: Math.max(fr.pennes[i], t[z] + 0.1) });
  }
});
petites.sort((a, b) => !!b.fond - !!a.fond);

// 9. Le nom de chaque partie, pose au bord de sa plante la ou le papier est libre.
for (const f of petites) occupe.push([f.p[0] + Math.cos(f.an) * f.lg / 2, H - f.p[1] - Math.sin(f.an) * f.lg / 2, f.lg * 0.45]);
for (const p of plantes) {
  const fl = pousses.filter((e) => e.p === p).flatMap((e) => e.fl), demi = p.b.titre.length * 9.5; let mieux;
  for (let x = demi + 40; x < W - demi - 40; x += 20) for (let y = 60; y < H - 190; y += 20) {
    let v = Infinity; for (let u = -1; u <= 1; u += 0.25) v = Math.min(v, vide(x + u * demi, y, occupe)); if (v < 21) continue;
    const pres = fl.map((f) => dist([f.x, f.y], [x, y])).sort((a, b) => a - b), note = pres[0] + 0.6 * pres[Math.min(pres.length - 1, 9)];
    if (!mieux || note < mieux.note) mieux = { note, x, y };
  }
  if (!mieux) throw new Error("pas de place pour le nom de " + p.b.titre);
  for (let u = -1; u <= 1; u += 0.2) occupe.push([mieux.x + u * demi, mieux.y, 24]);
  etiquettes.push({ x: mieux.x, y: mieux.y, titre: p.b.titre, t: p.b.paliers[0].t, k: p.k, teinte: color.inkRgb(p.b.encre, 0.72) });
}

// 10. Peindre les couches : tiges, lien, puis une planche de vignettes par organe, pour les faire pousser une a une.
const rendu = (pt, w, h) => { const c = document.createElement("canvas"); c.width = w; c.height = h; const l = toDisplayList(pt.scene()); try { const o = new OffscreenCanvas(w, h), g = new WebGLRenderer(o); g.draw(l, { scale: 1 }); c.getContext("2d").drawImage(o, 0, 0); } catch (e) { console.log("2d", String(e)); drawCanvas2D(c.getContext("2d"), l, { scale: 1 }); } return c; };
fils.paint(ptT);
leaf.leaflets(ptT, rng.fork("folioles"), folioles);
const cT = rendu(ptT, W, H), ptN = toile(); ptN.palette = { ...ptN.palette, stems: LIEN };
{ const [x, y] = LIEN_XY, rn = rng.fork("lien"), tr = (pts, w) => brush.stem(ptN, rn, pts, w, tune.PLANT);
  for (let i = 0; i < 7; i++) { const yy = y - 15 + i * 5, l = 19 - Math.abs(i - 3) * 0.8, pts = []; for (let z = 0; z <= 12; z++) { const u = z / 12; pts.push(P([x - l + 2 * l * u, yy + 5 * Math.sin(PI * u) + (i % 2 ? 4 : -4) * (u - 0.5)])); } tr(pts, (t) => 2.3 - 1.1 * Math.abs(t - 0.5)); }
  const boucle = (sx, L, hh) => { const pts = []; for (let z = 0; z <= 40; z++) { const a = TAU * z / 40; pts.push(P([x + sx * (16 + L * (1 - Math.cos(a)) / 2), y + 4 + hh * Math.sin(a) * (1 - Math.cos(a)) / 2 + 14 * (1 - Math.cos(a)) / 2])); } tr(pts, (t) => 1.5 + 0.9 * Math.sin(PI * t)); };
  boucle(1, 84, 24); boucle(-1, 74, -22);
  for (const [sx, a, b] of [[1, 62, 118], [-1, 48, 134]]) { const pts = []; for (let z = 0; z <= 20; z++) { const u = z / 20; pts.push(P([x + sx * (12 + a * u + 12 * Math.sin(u * 5)), y + 6 + b * u ** 1.2])); } tr(pts, (t) => 2.2 - 1.5 * t); }
}
const cN = rendu(ptN, W, H), base = toile().palette;
function vignettes(liste, cote, peint) {
  const col = Math.floor(3800 / cote), lig = Math.ceil(liste.length / col), pt = new Painter({ width: col * cote, height: lig * cote, palette: { ...tune.PALETTE, leaves: "blue-grey" }, paper: undefined });
  liste.forEach((e, i) => { const x = (i % col + 0.5) * cote, y = lig * cote - (Math.floor(i / col) + 0.5) * cote; peint(pt, e, x, y); });
  return { c: rendu(pt, col * cote, lig * cote), col, cote };
}
const vL = vignettes(feuilles, 300, (pt, f, x, y) => { pt.palette = verdure(base, f.encre); const op = leaf.options(f.r, f.lg, f.an, (k) => (k === f.genre ? 1 : 0)); leaf.leaf(pt, f.r.fork("lame"), x, y, f.an, op); });
const vP = vignettes(petites, 190, (pt, f, x, y) => {
  pt.palette = verdure(base, f.encre); const op = leaf.options(f.r, f.lg, f.an, (k) => (k === "lance" ? 1 : 0)); op.len = f.lg;
  if (f.genre === "penne") { op.width = Math.max(3.6, f.lg * 0.088); op.bend = f.cote * 0.35; op.hook = f.cote * 0.3; op.look = "vivid"; }
  leaf.leaf(pt, f.r.fork("lame"), x, y, f.an, op);
});
fleurs.sort((a, b) => a.R - b.R);                         // les grandes devant
const vF = vignettes(fleurs, 128, (pt, f, x, y) => { pt.palette = { ...base, blooms: f.encre }; fleurir(pt, f.r, x, y, f.R, f.langage, f.petale); });
const LANGAGES = Object.keys(FORMES).map((langage) => ({ langage, r: rng.fork("modele" + langage) }));
const vM = vignettes(LANGAGES, 88, (pt, m, x, y) => { pt.palette = { ...base, blooms: "blue-grey" }; fleurir(pt, m.r, x, y, 26, m.langage, "round"); });

window.bouquet = {
  W, H, duree: d.duree, tiges: cT.toDataURL(), lien: cN.toDataURL(), lienXY: LIEN_XY, traits, etiquettes,
  feuilles: vL.c.toDataURL(), colL: vL.col, coteL: vL.cote, lf: feuilles.map((f) => ({ x: f.p[0], y: H - f.p[1], t: f.t })),
  petites: vP.c.toDataURL(), colP: vP.col, coteP: vP.cote, lp: petites.map((f) => ({ x: f.p[0], y: H - f.p[1], t: f.t, penne: f.genre === "penne" })),
  fleurs: vF.c.toDataURL(), colF: vF.col, coteF: vF.cote, ff: fleurs.map(({ x, y, R, t, langage, k, touches, chemin }) => ({ x, y, R, t, langage, k, touches, chemin })),
  modeles: vM.c.toDataURL(), colM: vM.col, coteM: vM.cote, lm: LANGAGES.map(({ langage }) => ({ langage })),
};
const c = document.getElementById("c"), g = c.getContext("2d"); c.width = W; c.height = H;
const coller = (v, i, x, y) => g.drawImage(v.c, (i % v.col) * v.cote, Math.floor(i / v.col) * v.cote, v.cote, v.cote, x - v.cote / 2, y - v.cote / 2, v.cote, v.cote);
g.drawImage(cT, 0, 0); g.drawImage(cN, 0, 0);
feuilles.forEach((f, i) => coller(vL, i, f.p[0], H - f.p[1]));
petites.forEach((f, i) => coller(vP, i, f.p[0], H - f.p[1]));
fleurs.forEach((f, i) => coller(vF, i, f.x, f.y));
g.font = "italic 30px Georgia"; g.textAlign = "center"; for (const e of etiquettes) { g.fillStyle = `rgb(${e.teinte.map((v) => Math.round(v * 255))})`; g.fillText(e.titre, e.x, e.y + 9); }
document.title = "pret"; console.log("pret", fleurs.length, feuilles.length, petites.length, traits.length, "silhouette", Math.round(b0));
