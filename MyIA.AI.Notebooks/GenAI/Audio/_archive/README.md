# Archive audio — quels accords le modèle a-t-il entendus ?

[↑ Audio](../README.md) · [Applications](../04-Applications/README.md) · [Écouter les rendus actuels](../04-Applications/Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb)

Deux spectrogrammes sont placés côte à côte. À gauche, une succession d’accords joués avec des ondes carrées. À droite, un choral baroque produit par MusicGen. Avant de chercher ce qui distingue les deux timbres, regardez ce que le générateur a reçu. Dans l’ancien carnet, **seule la consigne écrite entre dans le modèle**. La suite de notes sert à fabriquer le son de référence.

Le cours actuel donne aussi à MusicGen-melody un signal de conditionnement. Ce changement explique pourquoi les expériences ont des noms si proches et pourquoi leurs résultats ne sont pas interchangeables.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le registre mène au support à utiliser aujourd’hui. Pour retrouver les mesures d’origine, suivez [la durée des deux extraits](#de-six-secondes-à-la-fenêtre-commune). Pour comparer les protocoles, regardez [ce que reçoit le générateur](#disposition-par-section).

## Registre

| Fichier archivé | Verdict daté | Successeur | Décision |
|---|---|---|---|
| [RenduGenAI · version initiale](Audio-04-14-VoiceLeading-RenduGenAI-Python.ipynb) | OBSOLETE le 2026-09-02, doublon du parcours 04-14 | [Rendu GenAI · version développée](../04-Applications/Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb) | [Retrait du doublon](https://github.com/jsboige/CoursIA/pull/13882) |

## Approfondissements — Licence

### Disposition par section

| Dans l’archive | Dans le cours actuel | Ce qu'on y apprend |
|---|---|---|
| Présentation du passage des hauteurs au son | Sections 1 et 2, problème du rendu et conduite des voix | Un accord indique quelles hauteurs faire entendre. Le timbre, les attaques et le niveau sonore restent à choisir. |
| Construction de la référence et génération | Sections 2 à 4, référence synthétique et conditionnement mélodique | Le cours décline une progression de ré mineur, sol, do, fa, sol et do selon les consignes baroque, jazz et contemporaine. |
| Lecture des spectrogrammes et calcul des descripteurs | Section 5, comparaison mesurée, puis exercices | Confronter l’impression de brillance à la répartition des fréquences, puis revenir à l’écoute. |

### De six secondes à la fenêtre commune

La référence de l’archive dure six secondes à 32 kHz. La génération s’arrête à 158 080 échantillons, soit 4,94 secondes. La cellule de comparaison coupe les deux extraits à cette longueur. Voilà pourquoi le niveau efficace de la référence, ou RMS, passe de 0,1580 sur le signal entier à 0,1590 dans la comparaison.

Le centroïde spectral situe le centre de gravité du spectre. Dans cette fenêtre commune, il vaut 3 604,8 Hz pour les ondes carrées et 1 035,2 Hz pour le choral généré. On pouvait s’attendre à ce qu’un rendu plus élaboré occupe davantage les hautes fréquences. Les harmoniques des ondes carrées rendent la référence particulièrement brillante. Le RMS du choral vaut en outre 0,0596. Pour juger les timbres à l’oreille, commencez par rapprocher les niveaux d’écoute.

Le tableau de la version actuelle donne 4 038 Hz pour sa référence, 4 015 Hz pour le rendu baroque, 3 880 Hz pour le jazz et 2 597 Hz pour le contemporain. Le générateur, la référence et les consignes ont changé. Deux centroïdes voisins peuvent cacher des notes ou des rythmes différents. Pour étudier la fidélité aux accords, il faudrait retrouver les hauteurs au fil du temps et les confronter à la progression initiale.

## Provenance

Le [registre de septembre](https://github.com/jsboige/CoursIA/pull/17752) a documenté la disposition des sections. Le [renommage de novembre](https://github.com/jsboige/CoursIA/pull/28393) et la [mise en forme de décembre](https://github.com/jsboige/CoursIA/pull/31871) expliquent les chemins actuels. L’archive reste consultable pour ses sorties historiques. Les nouvelles expériences se poursuivent dans les [applications audio](../04-Applications/README.md).
