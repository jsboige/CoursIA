"""Genere `fig_hmm_passe_futur.svg` : premier etat de l'animation HMM.

Remplace `images/img_054.png` sur la diapositive 66 (« Independance
conditionnelle dans un HMM », `slides.md:1403`), clic 0 de l'animation.
Accent de cette image : anneau rouge sur l'etat present X_3, points
d'interrogation au-dessus de X_2 (passe) et de X_4 (futur) — « le futur
depend du passe seulement par l'etat present » (`slides.md:1385`).

Ecarts a l'original : la seconde observation portait E_1, elle porte E_2 ;
police sans empattement, palette du deck, fond transparent. Les deux autres
etats de l'animation sont `gen_fig_hmm_observation_courante.py` et
`gen_fig_hmm_quiz.py` ; la geometrie, commune, vit dans `fig04_hmm.py`.

Usage :
    python gen_fig_hmm_passe_futur.py            # ecrit le SVG
    python gen_fig_hmm_passe_futur.py --check    # n'ecrit rien, signale les ecarts
    python gen_fig_hmm_passe_futur.py --preview apercu.png
"""

from __future__ import annotations

from fig04_hmm import ecrire

NOM = "hmm_passe_futur"
ACCENT = "passe_futur"

if __name__ == "__main__":
    raise SystemExit(ecrire(NOM, ACCENT))
