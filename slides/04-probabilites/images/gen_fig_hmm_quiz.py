"""Genere `fig_hmm_quiz.svg` : troisieme etat de l'animation HMM.

Remplace `images/img_056.png` sur la diapositive 66 (« Independance
conditionnelle dans un HMM », `slides.md:1405`), clic 2 de l'animation.
Accent de cette image : pas d'anneau, points d'interrogation sous E_2 et
sous E_3 — quiz : « sans evidence, les observations sont-elles
independantes ? Non. Elles communiquent par la chaine cachee »
(`slides.md:1397`).

Ecarts a l'original : police sans empattement, palette du deck, fond
transparent ; la figure a la meme geometrie que l'original. Les deux autres
etats de l'animation sont `gen_fig_hmm_passe_futur.py` et
`gen_fig_hmm_observation_courante.py` ; la geometrie, commune, vit dans
`fig04_hmm.py`.

Usage :
    python gen_fig_hmm_quiz.py            # ecrit le SVG
    python gen_fig_hmm_quiz.py --check    # n'ecrit rien, signale les ecarts
    python gen_fig_hmm_quiz.py --preview apercu.png
"""

from __future__ import annotations

from fig04_hmm import ecrire

NOM = "hmm_quiz"
ACCENT = "quiz"

if __name__ == "__main__":
    raise SystemExit(ecrire(NOM, ACCENT))
