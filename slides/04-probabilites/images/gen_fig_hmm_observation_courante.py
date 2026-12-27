"""Genere `fig_hmm_observation_courante.svg` : deuxieme etat de l'animation HMM.

Remplace `images/img_055.png` sur la diapositive 66 (« Independance
conditionnelle dans un HMM », `slides.md:1404`), clic 1 de l'animation.
Accent de cette image : anneau rouge sur l'etat present X_3, points
d'interrogation au-dessus de X_2 (passe) et sous E_3 (observation courante)
— « l'observation courante est independante du reste sachant l'etat
courant » (`slides.md:1391`).

Ecarts a l'original : police sans empattement, palette du deck, fond
transparent ; la figure a la meme geometrie que l'original agrandi x2. Les
deux autres etats de l'animation sont `gen_fig_hmm_passe_futur.py` et
`gen_fig_hmm_quiz.py` ; la geometrie, commune, vit dans `fig04_hmm.py`.

Usage :
    python gen_fig_hmm_observation_courante.py            # ecrit le SVG
    python gen_fig_hmm_observation_courante.py --check    # n'ecrit rien, signale les ecarts
    python gen_fig_hmm_observation_courante.py --preview apercu.png
"""

from __future__ import annotations

from fig04_hmm import ecrire

NOM = "hmm_observation_courante"
ACCENT = "observation"

if __name__ == "__main__":
    raise SystemExit(ecrire(NOM, ACCENT))
