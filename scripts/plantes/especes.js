// Les especes du jardin, communes au bouquet et a la marge. Une espece = une teinte, des petales, un feuillage.
// La couleur appartient a l'espece, jamais au langage du carnet.
// Moteur : web-flora (MIT, The tikz-flora authors), installe par npm.
import { flower, inks, tune } from "./node_modules/@alpaca-software/web-flora/dist/engine/index.js";

const rampe = (tons, h0, dh) => tons.map(([L, c], i) => {
  const h = (h0 + dh * i) * Math.PI / 180;
  return [L, c * Math.cos(h), c * Math.sin(h)];
});
// Deux teintes que le nuancier n'a pas : ses oranges virent au rouge dans les ombres, ses ors au brun.
inks.RAMPS["cuivre"] = rampe([[0.47, 0.125], [0.55, 0.15], [0.63, 0.172], [0.71, 0.172], [0.78, 0.145], [0.85, 0.1], [0.91, 0.055], [0.97, 0.02]], 47, 2.5);
inks.RAMPS["or"] = rampe([[0.55, 0.112], [0.64, 0.132], [0.72, 0.15], [0.79, 0.16], [0.85, 0.15], [0.9, 0.115], [0.94, 0.075], [0.975, 0.03]], 76, 2.4);

// Un meme lavis clair pour toutes les fleurs : seules la teinte et la forme des petales changent.
flower.LOOKS.clair = { ...flower.LOOKS.soft, strength: 1.08, streaks: 32, dark: 16, grain: 1.1, outline: 0.6 };
for (const forme of ["fan", "round", "obovate", "wedge"]) flower.STYLES["c-" + forme] = { kind: forme, look: "clair" };
tune.COLOR.grey_chance = 0;

export const TIGES = "sui-gyoku", LIEN = "yama-guri";
export const ESPECES = [
  { encre: "kon-peki", petale: "round", feuillage: "syo-ro", feuille: "feather" },
  { encre: "hana-ikada", petale: "fan", feuillage: "sui-gyoku", feuille: "acanthus" },
  { encre: "or", petale: "obovate", feuillage: "fukurokuju", feuille: "lance" },
  { encre: "murasaki-shikibu", petale: "wedge", feuillage: "shin-ryoku", feuille: "lance" },
  { encre: "cuivre", petale: "fan", feuillage: "ku-jaku", feuille: "feather" },
  { encre: "ebisu", petale: "obovate", feuillage: "sui-gyoku", feuille: "feather" },
  { encre: "edo-murasaki", petale: "round", feuillage: "shin-ryoku", feuille: "acanthus" },
];
/** La palette d'une feuille : tout le dessin dans l'encre du feuillage. */
export const verdure = (palette, encre) => ({ ...palette, hero: encre, blooms: encre, leaves: encre, ghost: encre, sprays: encre });

// Le langage d'un carnet ne change ni l'espece ni la teinte : il change la forme de la fleur, comme les
// varietes d'une meme plante. Simple pour Python, double pour C#, etoilee pour Rust, en lis pour Lean.
flower.LOOKS.fonce = { ...flower.LOOKS.clair, strength: 1.5, dark: 24, outline: 0.75 };
export const FORMES = {
  "Python": (pt, r, x, y, R, petale) => flower.bloom(pt, r, x, y, R, { style: "c-" + petale }),
  "C#": (pt, r, x, y, R) => {
    flower.bloom(pt, r.fork("dehors"), x, y, R * 1.04, { kind: "round", look: "clair", petals: 9, width: 0.3 });
    flower.bloom(pt, r.fork("dedans"), x, y, R * 0.62, { kind: "round", look: "fonce", petals: 7, width: 0.36 });
  },
  "Rust": (pt, r, x, y, R) => {
    flower.bloom(pt, r, x, y, R * 1.12, { kind: "lance", look: "fonce", petals: 13, width: 0.13 });
    const coeur = Array.from({ length: 16 }, (_, k) => [x + R * 0.25 * Math.cos(k * Math.PI / 8), y + R * 0.25 * Math.sin(k * Math.PI / 8)]);
    pt.fill(coeur, [0.56, 0.3, 0.14], 1);
  },
  "Lean": (pt, r, x, y, R) => flower.bloom(pt, r, x, y, R * 1.15, { kind: "lance", look: "clair", petals: 6, width: 0.3 }),
};
export const fleurir = (pt, r, x, y, R, langage, petale) => (FORMES[langage] ?? FORMES["Python"])(pt, r, x, y, R, petale);
