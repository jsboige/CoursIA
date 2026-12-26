"""La cle du cache `.lake` porte le rev de la dependance (#29465).

Acceptation 3 de #29465 : « Cache ecrit sous une cle par rev de la
dependance ». Le manifeste (`lake-manifest.json`) porte les revs epingles ;
son hash dans la cle du cache `.lake` EST cette cle par rev.

Trois proprietes font foi ici :

1. **Les trois copies de la cle sont identiques.** `lean-build.yml`,
   `lean-axiom.yml` et l'action composite `actions/lean-build/action.yml`
   declarent la meme cle — le commentaire du fichier l'affirme, rien ne le
   verifiait. Une divergence servirait deux caches differents pour le meme
   lac.
2. **Le manifeste est dans le jeu hache.** Sans lui, un changement de pin
   ne change pas la cle : le cache d'un ancien rev est servi tel quel.
3. **Le manifeste est sur le disque quand la cle est calculee.**
   `hashFiles` rend une chaine vide pour un chemin absent : une cle
   calculee avant le checkout (ou avant l'etape qui lit le manifeste)
   perdrait silencieusement le composant manifeste. L'etape
   `Resolve shared Mathlib rev` lit deja ce fichier : elle sert de témoin
   d'ordre.
"""
from __future__ import annotations

import re
from pathlib import Path

RACINE = Path(__file__).resolve().parents[2]

FICHIERS = (
    ".github/workflows/lean-build.yml",
    ".github/workflows/lean-axiom.yml",
    ".github/actions/lean-build/action.yml",
)

_CLE = re.compile(r"^\s*key:\s*(lake-\$\{\{.*)$", re.MULTILINE)


def _texte(chemin: str) -> str:
    return (RACINE / chemin).read_text(encoding="utf-8")


def _cle(chemin: str) -> str:
    cles = _CLE.findall(_texte(chemin))
    assert len(cles) == 1, f"{chemin} : une seule cle de cache attendue, trouvees {len(cles)}"
    return cles[0].strip()


def _position(chemin: str, motif: str) -> int:
    texte = _texte(chemin)
    trouve = texte.find(motif)
    assert trouve >= 0, f"{chemin} : motif absent -- {motif}"
    return trouve


class TestCleParRev:
    def test_les_trois_copies_de_la_cle_sont_identiques(self):
        cles = {chemin: _cle(chemin) for chemin in FICHIERS}
        reference = cles[FICHIERS[0]]
        for chemin, cle in cles.items():
            assert cle == reference, f"{chemin} : la cle differe de {FICHIERS[0]}"

    def test_le_manifeste_est_dans_le_jeu_hache(self):
        for chemin in FICHIERS:
            cle = _cle(chemin)
            assert "hashFiles(" in cle, f"{chemin} : la cle ne hache rien"
            assert "lake-manifest.json" in cle, (
                f"{chemin} : le manifeste n'est pas dans le jeu hache -- "
                "la cle ne peut pas changer quand le pin change")

    def test_les_revs_du_manifeste_restent_dans_le_jeu_hache(self):
        for chemin in FICHIERS:
            cle = _cle(chemin)
            for attendu in ("lakefile.lean", "lean-toolchain"):
                assert attendu in cle, f"{chemin} : {attendu} absent du jeu hache"

    def test_le_manifeste_est_lu_avant_que_la_cle_ne_soit_calculee(self):
        """`hashFiles` rend vide pour un chemin absent : l'ordre compte."""
        for chemin in FICHIERS:
            avant = _position(chemin, "Resolve shared Mathlib rev")
            apres = _position(chemin, "Restore Lake build artifacts")
            assert avant < apres, (
                f"{chemin} : la cle est calculee avant que le manifeste "
                "soit lu dans l'espace de travail")

    def test_le_checkout_precede_la_cle_dans_les_deux_workflows(self):
        for chemin in (".github/workflows/lean-build.yml", ".github/workflows/lean-axiom.yml"):
            avant = _position(chemin, "uses: actions/checkout")
            apres = _position(chemin, "Restore Lake build artifacts")
            assert avant < apres, (
                f"{chemin} : la cle est calculee avant le checkout -- "
                "hashFiles rendrait une chaine vide")
