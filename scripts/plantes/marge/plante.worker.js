// Dessine la plante d'une serie avec les pinceaux de web-flora (MIT, The tikz-flora authors).
// La structure vient entierement de la page : une tige par chapitre, avec son espece (teinte, petales,
// feuillage) ; hampe = lecon, fleur = carnet. Deux especes ne partagent jamais une tige.
import { brush, color, flower, leaf, sprig, geom as G, tune, Painter, Rng } from "../node_modules/@alpaca-software/web-flora/dist/engine/index.js";
import { toDisplayList, WebGLRenderer, drawCanvas2D } from "../node_modules/@alpaca-software/web-flora/dist/index.js";
import { ESPECES, TIGES, verdure } from "../especes.js";

const PI = Math.PI, BAS = -PI / 2;

function composer(o) {
  const { W, H, chapitres, graine, fond } = o;
  const rng = new Rng(graine);
  const toile = () => new Painter({ width: W, height: H, palette: { ...tune.PALETTE, leaves: TIGES, leaflets: TIGES, stems: TIGES, sprays: TIGES }, paper: fond });
  const pt = toile(), pf0 = toile();
  const P = (x, y) => [x, H - y];          // la page descend, le moteur monte
  const boutons = [], tiges = [], fils = new sprig.Batch(), folioles = [], feuilles = [], fleurs = [], cibles = [];
  const S = W / 278;
  const xt = 0.13 * W, xr = 0.47 * W;
  const ft = rng.range(0, 2 * PI);
  const tronc = (y) => xt + 6 * S * Math.sin(y / 190 + ft) + 3 * S * Math.sin(y / 77);

  const premier = chapitres[0].y, dernier = chapitres[chapitres.length - 1];
  const total = chapitres.length;
  const wt = (k) => (4.6 - 2.4 * (k / total)) * S;

  chapitres.forEach((c, k) => {
    const r = rng.fork("chapitre" + k), esp = ESPECES[k % ESPECES.length], pied = c.y - 46 * S;
    const phase = r.range(0, 2 * PI), onde = r.range(150, 190);
    const fin = c.lecons[c.lecons.length - 1].y + (c.suite.length ? 64 : 26) * S;
    const monte = 170 * S;
    const axe = (y) => {
      const u = G.smoothstep(c.y, c.y + monte, y);
      const libre = xr + 15 * S * Math.sin((y - c.y) / onde + phase);
      return tronc(y) * (1 - u) + libre * u;
    };
    const w0 = 3.4 * S, w1 = 1.1 * S;
    const larg = (y) => w0 + (w1 - w0) * (Math.max(0, y - pied) / (fin - pied)) ** 0.8;
    for (let a = pied; a < fin - 1; a += 700) {
      const b = Math.min(a + 700, fin), pts = [];
      const o1 = b < fin - 1 ? 3 : 0;
      for (let y = a; y < b + o1 - 4; y += 9) pts.push(P(axe(y), y));
      pts.push(P(axe(b + o1), b + o1));
      tiges.push({ pts, w: (t) => larg(a + (b - a) * t) });
    }
    const cap = (y) => G.angle(P(axe(y), y), P(axe(y + 2), y + 2));

    // Le chapitre s'annonce par une grande feuille, tournee vers son titre.
    const yf = c.y + 40 * S, lf = r.fork("grande");
    feuilles.push({ esp, p: P(axe(yf), yf), ang: cap(yf) + 1.0, len: 92 * S, r: lf, grand: true });
    feuilles.push({ esp, p: P(axe(yf + 46 * S), yf + 46 * S), ang: cap(yf + 46 * S) - 0.95, len: 50 * S, r: r.fork("petite") });

    let cote = 1;
    c.lecons.forEach((l, i) => {
      const q = r.fork("lecon" + i);
      const n = l.carnets.length;
      cote = i % 2 === 0 ? 1 : -1;
      const y0 = Math.max(c.y + 30 * S, l.y - q.range(52, 70) * S), base = P(axe(y0), y0);
      const R = (n > 4 ? 12.5 : 15.5) * S;
      const portee = (cote > 0 ? q.range(66, 84) : q.range(52, 62)) * S;
      const but = P(axe(l.y) + cote * portee, l.y - 6 * S);
      const a0 = cap(y0) + cote * 0.35, a1 = BAS + cote * q.range(1.5, 1.9);
      const hampe = G.link(base, a0, but, a1, 0.42);
      const w = larg(y0) * 0.5 + 0.35 * S;
      fils.stem(hampe, w, 0.75 * S);

      // Une fleur par version de la lecon, en eventail au bout de la hampe.
      l.carnets.forEach((cn, j) => {
        const m0 = Math.floor((n - 1) / 2), u = n === 1 ? 0 : (j - m0) / Math.max(1, n - 1);
        let centre, arr;
        if (j === m0) { centre = but; arr = a1; }
        else {
          const t = 0.62 - 0.12 * Math.abs(u) * 2 + 0.05 * (j % 2);
          const k0 = Math.round(t * (hampe.length - 1)), s = hampe[k0];
          const dir = G.angle(hampe[k0], hampe[Math.min(hampe.length - 1, k0 + 2)]);
          const ecart = (n <= 3 ? 33 : 27) * S * (n - 1) * u * 1.02;
          centre = [but[0] - cote * Math.abs(u) * 2 * q.range(8, 14) * S, but[1] - ecart * 1.0];
          arr = a1 - Math.sign(u) * cote * 0.5;
          fils.stem(G.link(s, dir, centre, arr, 0.4), w * 0.62, 0.6 * S);
        }
        fleurs.push({ esp, c: centre, R: R * q.range(0.92, 1.1), r: q.fork("fleur" + j), cn });
        cibles.push({ x: centre[0], y: H - centre[1], R, href: cn.href, titre: cn.titre });
      });

      // Deux ou trois folioles sur la hampe, une feuille en face sur le rameau.
      for (const t of [0.3, 0.52]) {
        const k0 = Math.round(t * (hampe.length - 1)), s = hampe[k0];
        const dir = G.angle(hampe[k0 - 1], hampe[k0 + 1]);
        folioles.push([s[0], s[1], dir + (t < 0.4 ? 0.9 : -0.9), q.range(9, 14) * S]);
      }
      const yv = y0 + q.range(10, 26) * S;
      if (i % 2 === 1 || q.chance(0.55)) feuilles.push({ esp, p: P(axe(yv), yv), ang: cap(yv) - cote * q.range(0.7, 1.0), len: q.range(30, 44) * S, r: q.fork("feuille") });
      else folioles.push([...P(axe(yv), yv), cap(yv) - cote * 0.9, q.range(13, 18) * S]);
      // Long entre-noeud : une paire de folioles pour le tenir.
      const suiv = c.lecons[i + 1]?.y;
      if (suiv && suiv - l.y > 190 * S) {
        const ym = (l.y + suiv) / 2 - 30 * S;
        folioles.push([...P(axe(ym), ym), cap(ym) + 0.8, 16 * S], [...P(axe(ym + 9), ym + 9), cap(ym + 9) - 0.85, 13 * S]);
      }
    });
    // Les carnets que la page ne montre pas encore (liste paginee) attendent en boutons, en ombelle.
    if (c.suite.length) {
      const o0 = P(axe(fin), fin), ax = cap(fin - 3), m = c.suite.length, ouv = Math.min(2.5, 0.5 + 0.07 * m);
      c.suite.forEach((_, j) => {
        const u = m === 1 ? 0 : j / (m - 1) - 0.5, an = ax + u * ouv + r.jit(0.03);
        const lg = (j % 2 ? 62 : 80) * S * r.range(0.9, 1.08) * (1 - 0.35 * Math.abs(u));
        const rai = G.curve(o0, an - u * 0.5, lg, u * 0.7, 0, 14), bo = rai[rai.length - 1];
        fils.stem(rai, 0.8 * S, 0.45 * S);
        boutons.push([bo, G.angle(rai[12], bo), 9.5 * S, esp.encre]);
      });
      return;
    }
    // La pointe du rameau : un bouton.
    const pf = P(axe(fin), fin);
    fils.bud(pf[0], pf[1], cap(fin - 3), 9 * S);
    folioles.push([pf[0], pf[1] + 7 * S, cap(fin) + 0.9, 13 * S], [pf[0], pf[1] + 12 * S, cap(fin) - 0.9, 12 * S]);
  });

  const bois = pt.palette, sr = rng.fork("tiges");
  for (const t of tiges) brush.stem(pt, sr, t.pts, t.w, tune.PLANT);
  fils.paint(pt);
  leaf.leaflets(pt, rng.fork("folioles"), folioles);
  for (const f of feuilles) {
    pt.palette = verdure(bois, f.esp.feuillage);
    const op = f.grand ? leaf.options(f.r, f.len, f.ang, (k) => (k === f.esp.feuille ? 1 : 0)) : leaf.options(f.r, f.len, f.ang, (k) => (k === "lance" ? 1 : 0));
    leaf.leaf(pt, f.r.fork("lame"), f.p[0], f.p[1], f.ang, op);
  }
  for (const [b, an, lg, encre] of boutons) flower.bud(pt, b[0], b[1], an, lg, color.inkRgb(encre, 0.55));
  const fonds = pf0.palette;
  for (const f of fleurs) {
    pf0.palette = { ...fonds, blooms: f.esp.encre };
    flower.bloom(pf0, f.r, f.c[0], f.c[1], f.R, { style: "c-" + f.esp.petale });
  }
  const noeuds = chapitres.map((c) => ({ y: c.y, x: tronc(c.y) }));
  return { liste: toDisplayList(pt.scene()), fleuri: toDisplayList(pf0.scene()), cibles, noeuds };
}

function peindre(liste, W, h, dpr, y0, toile) {
  toile.width = Math.round(W * dpr); toile.height = Math.round(h * dpr);
  try {
    toile.gl ??= new WebGLRenderer(toile);
    toile.gl.draw(liste, { scale: dpr, y0 });
    return toile.transferToImageBitmap();
  } catch (e) {
    const c = new OffscreenCanvas(toile.width, toile.height);
    drawCanvas2D(c.getContext("2d"), liste, { scale: dpr, y0 });
    return c.transferToImageBitmap();
  }
}

self.onmessage = (e) => {
  try {
    const o = e.data, t0 = performance.now();
    const { liste, fleuri, cibles, noeuds } = composer(o);
    self.postMessage({ cibles, noeuds, ms: performance.now() - t0 });
    const toile = new OffscreenCanvas(8, 8);
    for (let y = 0; y < o.H; y += o.pan) {
      const h = Math.min(o.pan, o.H - y), image = peindre(liste, o.W, h, o.dpr, y, toile);
      self.postMessage({ y, h, image, ms: performance.now() - t0 }, [image]);
      // Chaque fleur est decoupee dans la bande ou tombe son coeur, avec un peu de marge autour.
      const marge = 40, bande = peindre(fleuri, o.W, h + 2 * marge, o.dpr, y - marge, toile);
      for (const [i, c] of cibles.entries()) {
        if (c.y < y || c.y >= y + h) continue;
        const q = Math.round(c.R * 1.35 * o.dpr), u = new OffscreenCanvas(2 * q, 2 * q);
        u.getContext("2d").drawImage(bande, Math.round(c.x * o.dpr) - q, Math.round((c.y - y + marge) * o.dpr) - q, 2 * q, 2 * q, 0, 0, 2 * q, 2 * q);
        const petite = u.transferToImageBitmap();
        self.postMessage({ i, demi: q / o.dpr, petite }, [petite]);
      }
    }
    self.postMessage({ fini: performance.now() - t0 });
  } catch (err) { self.postMessage({ erreur: String(err?.stack ?? err) }); }
};
