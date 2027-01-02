"""Le bouquet d'une serie, en images fixes ou en film.

    python scripts/plantes/bouquet/filmer.py search --image 8,30
    python scripts/plantes/bouquet/filmer.py search --film

Les couches (tiges, lien, feuilles, fleurs) sont peintes une fois par le navigateur ; la pousse est
composee ici, image par image, d'apres l'historique git. Sorties : scripts/plantes/essai/ (hors depot).
"""
from __future__ import annotations

import argparse
import base64
import bisect
import functools
import io
import json
import math
import pathlib
import subprocess
import sys

import numpy as np
from PIL import Image, ImageDraw, ImageFilter, ImageFont

ICI = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(ICI), str(ICI.parent)]

import histoire  # noqa: E402
import plan as plans  # noqa: E402
import service  # noqa: E402

LARGEUR, IPS, TENUE = 1920, 30, 5.2
PAPIER, ENCRE, GRIS = (251, 250, 245), (43, 56, 68), (104, 117, 126)
MOIS = "janvier février mars avril mai juin juillet août septembre octobre novembre décembre".split()
LANGAGES = ["Python", "C#", "Rust", "Lean"]
POLICES = {"droite": ("georgia.ttf", "DejaVuSerif.ttf"), "italique": ("georgiai.ttf", "DejaVuSerif-Italic.ttf")}


def peindre(plan: dict, essai: pathlib.Path) -> dict:
    """Fait peindre les couches par le navigateur et les rapporte."""
    from playwright.sync_api import sync_playwright

    (essai / "plan.json").write_text(json.dumps(plan, ensure_ascii=False), encoding="utf-8")
    serveur, adresse = service.en_fond()
    with sync_playwright() as p:
        nav = p.chromium.launch(args=["--use-angle=swiftshader", "--enable-unsafe-swiftshader", "--ignore-gpu-blocklist"])
        page = nav.new_page(viewport={"width": 1500, "height": 750})
        page.goto(f"{adresse}/bouquet/bouquet.html?plan=/essai/plan.json")
        page.wait_for_function("document.title === 'pret'", timeout=120_000)
        couches = page.evaluate("window.bouquet")
        nav.close()
    serveur.shutdown()
    return couches


def premultiplier(image: Image.Image) -> np.ndarray:
    a = np.asarray(image, np.float32).copy()
    a[..., :3] *= a[..., 3:] / 255
    return a


def reduire(a: np.ndarray, l: int, h: int) -> np.ndarray:  # noqa: E741
    """Reduction en alpha premultiplie : pas de frange sombre autour des petales."""
    canaux = [np.asarray(Image.fromarray(a[..., c]).resize((l, h), Image.LANCZOS)) for c in range(4)]
    return np.stack(canaux, -1).clip(0, 255)


def poser(fond: np.ndarray, v: np.ndarray, x: float, y: float, alpha: float = 1.0) -> None:
    h, l = v.shape[:2]  # noqa: E741
    x0, y0 = round(x - l / 2), round(y - h / 2)
    a0, b0 = max(0, -x0), max(0, -y0)
    a1, b1 = min(l, fond.shape[1] - x0), min(h, fond.shape[0] - y0)
    if a1 <= a0 or b1 <= b0:
        return
    m, z = v[b0:b1, a0:a1], fond[y0 + b0:y0 + b1, x0 + a0:x0 + a1]
    z[:] = z * (1 - alpha * m[..., 3:] / 255) + alpha * m[..., :3]


def ressort(u: float) -> float:
    """L'ouverture d'une fleur : elle depasse un peu sa taille, puis se pose."""
    return 0.0 if u <= 0 else 1.0 if u >= 1 else 1 + 2.4 * (u - 1) ** 3 + 1.4 * (u - 1) ** 2


def doux(u: float) -> float:
    u = max(0.0, min(1.0, u))
    return u * u * (3 - 2 * u)


@functools.lru_cache(None)
def police(style: str, taille: int) -> ImageFont.FreeTypeFont:
    for nom in POLICES[style]:
        try:
            return ImageFont.truetype(nom, taille)
        except OSError:
            continue
    raise FileNotFoundError(f"aucune police parmi {POLICES[style]}")


@functools.lru_cache(None)
def texte(s: str, style: str, taille: int, couleur: tuple[int, int, int]) -> np.ndarray:
    ss = 3
    f = police(style, taille * ss)
    (x0, _, x1, _), (_, y0, _, y1), m = f.getbbox(s), f.getbbox("Cpy"), 6 * ss
    image = Image.new("RGBA", (round(x1 - x0) + 2 * m, round(y1 - y0) + 2 * m), couleur + (0,))
    ImageDraw.Draw(image).text((m - x0, m - y0), s, font=f, fill=couleur + (255,))
    return reduire(premultiplier(image), image.width // ss, image.height // ss)


def etiquette(titre: str, teinte: list[float]) -> tuple[np.ndarray, np.ndarray]:
    """Le nom d'une partie, dans la teinte de son espece, et le halo qui l'allume."""
    nom = texte(titre, "italique", 25, tuple(round(v * 255) for v in teinte))
    h, l = nom.shape[:2]  # noqa: E741
    m = 26
    ombre = Image.new("L", (l + 2 * m, h + 2 * m), 0)
    ImageDraw.Draw(ombre).rounded_rectangle([m - 4, m + 2, m + l + 4, m + h - 2], 14, fill=255)
    halo = Image.new("RGBA", ombre.size, (246, 184, 70, 0))
    halo.putalpha(ombre.filter(ImageFilter.GaussianBlur(11)).point(lambda v: int(v * 0.85)))
    return nom, premultiplier(halo)


class Film:
    def __init__(self, plan: dict, couches: dict) -> None:
        self.plan, self.f = plan, LARGEUR / couches["W"]
        self.hauteur = round(couches["H"] * self.f)
        self.duree = plan["duree"] + TENUE
        self.tiges, self.lien = (reduire(premultiplier(self._image(couches[k])), LARGEUR, self.hauteur) for k in ("tiges", "lien"))
        self.carte = self._carte(couches["traits"])
        self.feuilles = self._vignettes(couches, "feuilles", "lf", "L")
        petites = self._vignettes(couches, "petites", "lp", "P")
        self.feuilles += petites
        self.soutiens = [sorted(e["t"] for e in petites if e["penne"] == lean) for lean in (False, True)]
        self.fleurs = self._vignettes(couches, "fleurs", "ff", "F")
        self.modeles = {m["langage"]: reduire(premultiplier(m["im"]), 44, 44) for m in self._vignettes(couches, "modeles", "lm", "M")}
        self.etiquettes = [self._etiquette(e) for e in couches["etiquettes"]]
        for x in self.fleurs:
            x["touches"] = [u for u in sorted(x["touches"]) if u > x["t"] + 0.8]
        self.naissances = sorted(x["t"] for x in self.fleurs)
        self.par_langage = {k: v for k in LANGAGES if (v := sorted(x["t"] for x in self.fleurs if x["langage"] == k))}
        grain = np.random.default_rng(3).normal(0, 1.1, (self.hauteur, LARGEUR, 1)).astype(np.float32)
        self.papier = np.array(PAPIER, np.float32) + grain
        self.cache: dict[tuple[int, float], np.ndarray] = {}

    @staticmethod
    def _image(url: str) -> Image.Image:
        return Image.open(io.BytesIO(base64.b64decode(url.split(",")[1]))).convert("RGBA")

    def _vignettes(self, couches: dict, planche: str, liste: str, suffixe: str) -> list[dict]:
        image, col, cote = self._image(couches[planche]), couches["col" + suffixe], couches["cote" + suffixe]
        return [dict(e, im=image.crop((i % col * cote, i // col * cote, (i % col + 1) * cote, (i // col + 1) * cote)))
                for i, e in enumerate(couches[liste])]

    def _carte(self, traits: list[dict]) -> np.ndarray:
        """A chaque pixel de tige, l'instant ou la pousse l'atteint."""
        f, carte = self.f, Image.new("F", (LARGEUR, self.hauteur), 1e6)
        g = ImageDraw.Draw(carte)
        segments = [(t["t"][i + 1], t["pts"][i], t["pts"][i + 1], t["w"] * f) for t in traits for i in range(len(t["pts"]) - 1)]
        for t, a, b, e in sorted(segments, key=lambda s: -s[0]):
            g.line([a[0] * f, a[1] * f, b[0] * f, b[1] * f], fill=t, width=max(3, round(e)))
            g.ellipse([b[0] * f - e / 2, b[1] * f - e / 2, b[0] * f + e / 2, b[1] * f + e / 2], fill=t)
        return np.asarray(carte, np.float32)

    def _etiquette(self, e: dict) -> dict:
        nom, halo = etiquette(e["titre"], e["teinte"])
        # Une naissance allume le nom ; une modification le tiedit a peine.
        chocs = sorted([(x["t"], 0.7) for x in self.fleurs if x["k"] == e["k"]]
                       + [(u, 0.035) for x in self.fleurs if x["k"] == e["k"] for u in x["touches"] if u > x["t"] + 0.3])
        return dict(e, nom=nom, halo=halo, chocs=chocs, chaleur=0.0, i=0)

    def _taille(self, e: dict, s: float) -> np.ndarray:
        s = round(max(0.06, s) * 48) / 48
        cle = (id(e), s)
        if cle not in self.cache:
            n = max(2, 2 * round(e["im"].width * self.f * s / 2))
            self.cache[cle] = reduire(premultiplier(e["im"]), n, n)
        return self.cache[cle]

    def reprendre(self, t: float) -> None:
        """Avant une image isolee : rejoue seulement les derniers chocs recus par chaque etiquette."""
        for e in self.etiquettes:
            e["i"], e["chaleur"] = bisect.bisect_right([c[0] for c in e["chocs"]], t - 0.25), 0.0

    def image(self, t: float) -> np.ndarray:
        f, fond = self.f, self.papier.copy()
        a = np.clip((t - self.carte) / 0.07, 0, 1)[..., None]
        fond = fond * (1 - a * self.tiges[..., 3:] / 255) + a * self.tiges[..., :3]
        poser(fond, self.lien, LARGEUR / 2, self.hauteur / 2, doux((t - 0.5) / 0.6))
        for e in self.feuilles:
            u = (t - e["t"]) / 0.9
            if u > 0:
                poser(fond, self._taille(e, doux(u)), e["x"] * f, e["y"] * f, min(1, u * 4))
        for x in self.fleurs:
            u = (t - x["t"]) / 0.75
            if u <= 0:
                continue
            s, k = ressort(u), bisect.bisect_right(x["touches"], t) - 1
            if k >= 0 and u > 1:                         # une modification fait battre la fleur
                s *= 1 + 0.2 * math.exp(-(t - x["touches"][k]) / 0.16)
            poser(fond, self._taille(x, s), x["x"] * f, x["y"] * f, min(1, u * 5))
        for e in self.etiquettes:
            while e["i"] < len(e["chocs"]) and e["chocs"][e["i"]][0] <= t:
                e["chaleur"] = min(4.0, e["chaleur"] + e["chocs"][e["i"]][1])
                e["i"] += 1
        plus_chaude = max(1e-6, *(e["chaleur"] for e in self.etiquettes))
        for e in self.etiquettes:
            # L'eclat est relatif : la partie qui recoit le plus ressort, les autres tiedissent.
            feu = (1 - math.exp(-e["chaleur"] / 0.6)) * (e["chaleur"] / plus_chaude) ** 1.6
            alpha = doux((t - e["t"] - 0.25) / 0.5)
            poser(fond, e["halo"], e["x"] * f, e["y"] * f, alpha * feu)
            poser(fond, e["nom"], e["x"] * f, e["y"] * f, alpha * (0.62 + 0.38 * feu))
            e["chaleur"] *= math.exp(-1 / IPS / 0.36)
        self._legende(fond, t)
        return fond.clip(0, 255).astype(np.uint8)

    def _legende(self, fond: np.ndarray, t: float) -> None:
        def a_gauche(v: np.ndarray, x: float, y: float, alpha: float = 1.0) -> None:
            poser(fond, v, x + v.shape[1] / 2, y, alpha)

        a_gauche(texte(self.plan["nom"], "droite", 46, ENCRE), 48, 62)
        a_gauche(texte(self.plan["sous_titre"], "italique", 21, GRIS), 51, 106)
        n, mois = bisect.bisect_right(self.naissances, t), self.plan["mois"]
        _, annee, m = mois[max(0, bisect.bisect_right([x[0] for x in mois], t) - 1)]
        a_gauche(texte(f"{MOIS[m - 1]} {annee}", "italique", 30, ENCRE), 48, self.hauteur - 88)
        fichiers, modules = (bisect.bisect_right(v, t) for v in self.soutiens)
        compte = [f"{k} {nom}{'s' * (k > 1)}{suite}" for k, nom, suite in (
            (n, "carnet", ""), (fichiers, "fichier", " de soutien"), (modules, "module", " Lean")) if k]
        a_gauche(texte(", ".join(compte), "droite", 21, GRIS), 50, self.hauteur - 50)
        x = LARGEUR - 52
        for langage, instants in reversed(self.par_langage.items()):
            n = bisect.bisect_right(instants, t)
            x -= texte(f"{langage} {len(instants)}", "droite", 19, GRIS).shape[1]
            a_gauche(texte(f"{langage} {n}", "droite", 19, GRIS), x, self.hauteur - 50, 1.0 if n else 0.3)
            x -= 40                                      # la forme de la fleur dit le langage : un modele devant chaque nom
            a_gauche(self.modeles[langage], x - 2, self.hauteur - 50, 1.0 if n else 0.3)
            x -= 20

    def filmer(self, sortie: pathlib.Path) -> None:
        commande = ["ffmpeg", "-y", "-v", "error", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{LARGEUR}x{self.hauteur}",
                    "-r", str(IPS), "-i", "-", "-c:v", "libx264", "-crf", "17", "-preset", "slow", "-pix_fmt", "yuv420p",
                    "-movflags", "+faststart", str(sortie)]
        with subprocess.Popen(commande, stdin=subprocess.PIPE) as encodeur:
            for i in range(round(self.duree * IPS)):
                encodeur.stdin.write(self.image(i / IPS).tobytes())
        if encodeur.returncode:
            sys.exit(f"ffmpeg : code {encodeur.returncode}")


def main() -> None:
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("serie", help="nom d'une composition de series/, sans .json")
    a.add_argument("--image", help="secondes du film a rendre en PNG, separees par des virgules")
    a.add_argument("--film", action="store_true", help="rendre le film complet (ffmpeg requis)")
    o = a.parse_args()
    composition = json.loads((ICI / "series" / f"{o.serie}.json").read_text(encoding="utf-8"))
    essai = ICI.parent / "essai"
    essai.mkdir(exist_ok=True)
    nom = composition["serie"]
    etat, familles = histoire.charger()
    plan = plans.composer(composition, histoire.serie(nom, etat, familles), *histoire.soutiens(
        nom, histoire.vivants(histoire.journal(motif=histoire.PREFIXE + nom))))
    film = Film(plan, peindre(plan, essai))
    for t in map(float, (o.image or "").split(",") if o.image else []):
        film.reprendre(t)
        sortie = essai / f"{o.serie}-{t:g}.png"
        Image.fromarray(film.image(t)).save(sortie)
        print(sortie)
    if o.film:
        for e in film.etiquettes:
            e["i"], e["chaleur"] = 0, 0.0
        film.filmer(essai / f"{o.serie}.mp4")
        print(essai / f"{o.serie}.mp4")


if __name__ == "__main__":
    main()
