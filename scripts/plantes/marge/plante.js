// Lit la page d'une serie et fait pousser dans la marge la plante de ce qu'elle contient.
//   tige = un chapitre, a la hauteur de son titre, avec son espece ; hampe = une lecon, a la
//   hauteur de ses cartes ; fleur = un carnet, a la teinte de l'espece ; bouton = un carnet
//   des pages suivantes de la liste.
const LANGAGE = /-(Python|CSharp|Rust|Lean)(?=[-.]|$)/;

const nomDe = (a) => decodeURIComponent(a.getAttribute("href").split("/").pop()).replace(/\.(html|ipynb)$/, "");
const langageDe = (nom) => (nom.match(LANGAGE)?.[1] ?? "Python").toLowerCase();

export function lire(doc = document, win = window) {
  const haut = doc.documentElement.getBoundingClientRect().top;
  const chapitres = [];
  for (const s of doc.querySelectorAll("main section.level2")) {
    const h2 = s.querySelector("h2"), cartes = [...s.querySelectorAll(".g-col-1 a.quarto-grid-link")];
    if (!h2 || cartes.length === 0) continue;
    const lecons = new Map(), montrees = new Set(), suite = [], toutes = new Set();
    for (const a of cartes) {
      const r = a.getBoundingClientRect(), nom = nomDe(a), cle = nom.replace(LANGAGE, "");
      montrees.add(nom); toutes.add(cle);
      if (!lecons.has(cle)) lecons.set(cle, { cle, carnets: [], ys: [] });
      const l = lecons.get(cle);
      l.carnets.push({ langage: langageDe(nom), href: a.href, titre: a.querySelector(".listing-title")?.textContent.trim().replace(/\s+/g, " ") ?? nom });
      l.ys.push((r.top + r.bottom) / 2 - haut);
    }
    for (const g of s.querySelectorAll(".quarto-listing")) {
      for (const it of win["quarto-listings"]?.[g.id]?.items ?? []) {
        const a = it.elm?.querySelector("a.quarto-grid-link");
        if (!a || montrees.has(nomDe(a))) continue;
        suite.push(langageDe(nomDe(a))); toutes.add(nomDe(a).replace(LANGAGE, ""));
      }
    }
    const r = h2.getBoundingClientRect(), y = (r.top + r.bottom) / 2 - haut;
    const liste = [...lecons.values()].map((l) => ({ ...l, y: l.ys.reduce((a, b) => a + b, 0) / l.ys.length })).sort((a, b) => a.y - b.y);
    chapitres.push({ titre: h2.textContent.trim().split(" — ")[0], y, lecons: liste, suite, nLecons: toutes.size, nCarnets: cartes.length + suite.length });
  }
  // Deux lecons d'une meme rangee s'ecartent pour que leurs fleurs ne se couvrent pas.
  const place = (l) => 46 + 15 * Math.min(4, l.carnets.length);
  for (const c of chapitres) {
    for (let tour = 0; tour < 60; tour++) {
      for (let i = 1; i < c.lecons.length; i++) {
        const a = c.lecons[i - 1], b = c.lecons[i], manque = (place(a) + place(b)) / 2 * 0.8 - (b.y - a.y);
        if (manque > 0.5) { a.y -= manque / 2; b.y += manque / 2; }
      }
      const tete = c.y + 130 - c.lecons[0].y;
      if (tete > 0) c.lecons[0].y += tete;
    }
  }
  return chapitres;
}

const STYLE = `
.plante-serie{position:absolute;top:0;overflow:hidden;z-index:0;pointer-events:none}
.plante-bois{position:absolute;inset:0;transition:clip-path 1.1s cubic-bezier(.2,.6,.3,1)}
.plante-serie canvas{position:absolute;display:block}
.plante-fleur{position:absolute;border-radius:50%;pointer-events:auto;transform:scale(0) rotate(-50deg);transition:transform .9s cubic-bezier(.2,1.25,.4,1)}
.plante-fleur.ouverte{transform:none}
.plante-fleur.ouverte:hover,.plante-fleur.ouverte.allumee{transform:scale(1.28);transition-duration:.25s}
.plante-etiquette{position:absolute;font-size:11.5px;line-height:1.3;color:#2b3a55;background:#fdfcf8;border:1px solid #c9cfda;border-radius:3px;padding:3px 8px 4px 15px;white-space:nowrap;transform-origin:0 0;transform:rotate(-2.5deg);opacity:0;transition:opacity .6s .5s}
.plante-etiquette.lue{opacity:1}
.plante-etiquette::before{content:"";position:absolute;left:5px;top:8px;width:4px;height:4px;border:1px solid #8a94a8;border-radius:50%;background:#fff}
.plante-etiquette b{display:block;font-weight:600}
.plante-nom{position:fixed;z-index:20;max-width:300px;font-size:12.5px;line-height:1.35;color:#2b3a55;background:#fdfcf8;border:1px solid #c9cfda;border-radius:3px;padding:5px 9px;pointer-events:none;box-shadow:0 2px 8px #2b3a5522}
@media (prefers-reduced-motion:reduce){.plante-bois,.plante-fleur,.plante-etiquette{transition:none}}`;

export function planter({ graine, fond = [1, 1, 1] }) {
  let travail, couche, vue;
  const el = (nom, parent, classe) => { const e = document.createElement(nom); if (classe) e.className = classe; parent?.append(e); return e; };
  el("style", document.head).textContent = STYLE;
  const bulle = el("div", null, "plante-nom");

  const pousser = () => {
    couche?.remove(); travail?.terminate(); vue?.disconnect(); bulle.remove();
    const main = document.querySelector("main").getBoundingClientRect();
    const W = Math.round(Math.min(300, main.left - 14));
    if (W < 170) return;                       // pas de marge, pas de plante : la page reste nue
    const chapitres = lire();
    if (!chapitres.length) return;
    const H = Math.ceil(main.bottom + scrollY) + 60;
    couche = el("div", document.body, "plante-serie");
    couche.style.cssText = `left:${Math.round(main.left - 14 - W)}px;width:${W}px;height:${H}px`;
    const bois = el("div", couche, "plante-bois");
    // Les tiges descendent avec le lecteur ; ce qui a pousse reste.
    let front = 0;
    const suivre = () => {
      const y = scrollY + innerHeight * 0.92;
      if (y > front) { front = y; bois.style.clipPath = `inset(0 0 ${Math.max(0, H - front)}px 0)`; }
    };
    suivre(); addEventListener("scroll", suivre, { passive: true });
    vue = new IntersectionObserver((es) => {
      for (const e of es) if (e.isIntersecting) {
        vue.unobserve(e.target);
        setTimeout(() => e.target.classList.add(e.target.dataset.classe), 250 + (+e.target.dataset.rang || 0) * 140);
      }
    }, { rootMargin: "0px 0px -10% 0px" });

    const fleurs = [], parLien = new Map();
    const nommer = (a, titre) => {
      a.addEventListener("mouseenter", () => {
        const r = a.getBoundingClientRect(); bulle.textContent = titre; document.body.append(bulle);
        bulle.style.left = r.left + "px"; bulle.style.top = r.bottom + 8 + "px";
      });
      a.addEventListener("mouseleave", () => bulle.remove());
    };
    travail = new Worker(new URL("plante.worker.js", import.meta.url), { type: "module" });
    travail.onmessage = ({ data: d }) => {
      if (d.erreur) return console.error(d.erreur);
      if (d.fini) return console.log("plante : " + Math.round(d.fini) + " ms ; " + chapitres.map((c) => c.titre + " : " + c.nLecons + " lecons, " + c.nCarnets + " carnets").join(" ; "));
      if (d.cibles) {
        d.cibles.forEach((c, i) => {
          const a = el("a", couche, "plante-fleur");
          a.href = c.href; a.tabIndex = -1; a.setAttribute("aria-hidden", "true");
          a.style.cssText = `left:${c.x - c.R}px;top:${c.y - c.R}px;width:${2 * c.R}px;height:${2 * c.R}px`;
          a.dataset.classe = "ouverte"; a.dataset.rang = i % 3;
          nommer(a, c.titre); fleurs.push({ a, c }); parLien.set(c.href, a);
        });
        chapitres.forEach((c, k) => {
          const e = el("div", couche, "plante-etiquette"), n = d.noeuds[k];
          e.style.left = n.x + 13 + "px"; e.style.top = n.y - 62 + "px";
          el("b", e).textContent = c.titre; e.append(`${c.nLecons} leçons, ${c.nCarnets} carnets`);
          e.dataset.classe = "lue"; vue.observe(e);
        });
        // La carte survolee allume sa fleur.
        for (const x of document.querySelectorAll("main a.quarto-grid-link")) {
          const a = parLien.get(x.href); if (!a) continue;
          x.addEventListener("mouseenter", () => a.classList.add("allumee"));
          x.addEventListener("mouseleave", () => a.classList.remove("allumee"));
        }
        return;
      }
      const image = d.image ?? d.petite, t = document.createElement("canvas");
      t.width = image.width; t.height = image.height;
      t.getContext("2d").drawImage(image, 0, 0); image.close();
      if (d.petite) {
        const { a, c } = fleurs[d.i];
        t.style.cssText = `left:${c.R - d.demi}px;top:${c.R - d.demi}px;width:${2 * d.demi}px;height:${2 * d.demi}px`;
        a.append(t); vue.observe(a);
      } else {
        t.style.cssText = `left:0;top:${d.y}px;width:${W}px;height:${d.h}px`;
        bois.append(t);
      }
    };
    travail.postMessage({ W, H, chapitres, graine, fond, pan: 1200, dpr: Math.min(2, devicePixelRatio || 1) });
  };

  // La page se stabilise apres le chargement (grilles, polices), et ses listes se feuillettent.
  let cle = "", attente;
  const regarder = () => {
    clearTimeout(attente);
    attente = setTimeout(() => {
      const r = document.querySelector("main").getBoundingClientRect();
      const k = [innerWidth, Math.round(r.height), ...[...document.querySelectorAll("main a.quarto-grid-link")].map((a) => a.href)].join();
      if (k !== cle) { cle = k; pousser(); }
    }, 350);
  };
  const lancer = () => {
    const main = document.querySelector("main");
    new ResizeObserver(regarder).observe(main);
    for (const l of main.querySelectorAll(".quarto-listing .list")) new MutationObserver(regarder).observe(l, { childList: true });
    addEventListener("resize", regarder);
  };
  if (document.readyState === "complete") lancer(); else addEventListener("load", lancer);
}
