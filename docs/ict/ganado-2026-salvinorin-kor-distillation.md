# Distillation (#35630) — Ganado et al. 2026, « Opioid Receptors in Psychedelia »

> **Statut.** Note de lecture **LIGHT** rattachée à [#20463](https://github.com/jsboige/CoursIA/issues/20463) (série ICT-36x, F-Lens / LSD) — **pas** un carnet, **pas** un grain ICT-36x. **Deux qualités à ne pas confondre** : le **document** est LIGHT (une synthèse de lecture, sans donnée ni méthode propre, sans carnet) ; le **grain** qui le livre (PR #35718) est tagué `MED/docs`, parce qu'il porte une **re-mesure** — dépôt de la source au gisement, contrôle d'identité et d'intégrité, recomptage des termes du § 5.1 sur la copie archivée — et non la seule rédaction. Revue de synthèse : **aucune donnée MEG ou EEG propre**, et **aucune** des méthodes de #20463 n'y est mentionnée (comptes mesurés, § 4). Issue-source : [#35630](https://github.com/jsboige/CoursIA/issues/35630).
>
> **Objet.** Ce que la revue neuropharmacologique du salvinorin A apporte à la lecture de #20463 : un **cadre interprétatif** (les psychédéliques classiques engagent le système opioïde *indirectement*, via la 5-HT2A ; le salvinorin A active le KOR *directement*), et une **hypothèse discriminante** entre ces deux voies — jamais une quantité calculable ni une figure reproductible.
>
> **Avertissement méthodologique.** Les décomptes du § 5 sont mesurés sur le **texte extrait du PDF archivé** (`pdftotext -enc UTF-8`, 121 657 caractères hors séparateurs de page). Ils ne coïncident pas tous avec ceux de l'issue #35630, mesurés sur l'extraction de la **page HTML** (138 022 caractères) : l'HTML du éditeur porte en plus l'index des abréviations et les légendes de figures, d'où des fréquences plus élevées pour `BDNF`, `LSD`, `TrkB`, `mTOR`. **Aucune affirmation de l'issue n'est contredite** par la mesure PDF : les points structurants (absence de méthode, absence de donnée propre, présence/absence des noms) sont confirmés ; les écarts portent sur des fréquences, pas sur des faits.
>
> **Suite.** Grain proposé par l'issue : une note de lecture LIGHT rattachée à #20463 — c'est ce document. **Aucun carnet** : la revue n'offre ni données réutilisables, ni méthode, ni figure reproductible.

## 1. Source et identification

| Métadonnée | Valeur | Source |
|---|---|---|
| **Titre verbatim** | Opioid Receptors in Psychedelia: Indirect Serotonergic Modulation of Direct KOR Activation by Salvinorin A | première page du PDF archivé |
| **Auteurs** | Maximiliano Ganado, Carmen Rubio, Javier Pérez-Villavicencio, Norma Serrano, Héctor Romo-Parra, Ángel Lee, Moisés Rubio-Osornio | première page du PDF archivé |
| **Revue** | *Biomedicines* 2026, **14**(2), 476 | pied de la première page |
| **DOI** | [10.3390/biomedicines14020476](https://doi.org/10.3390/biomedicines14020476) | première page |
| **Dates** | reçu 15 janvier 2026, révisé 10 février, accepté 18 février, **publié 21 février 2026** | première page |
| **Licence** | *Creative Commons Attribution (CC BY)* — mention portée par l'éditeur sur la première page | première page |
| **Pagination** | 31 pages (A4) | `pdfinfo` sur le PDF archivé |
| **Gisement GDrive** | `G:\Mon Drive\MyIA\IA\Bibliographie IA\Consciousness\2026 - Ganado et al - Opioid Receptors in Psychedelia - Indirect Serotonergic Modulation of Direct KOR Activation by Salvinorin A (Biomedicines 14(2) 476, DOI 10.3390-biomedicines14020476, CC BY, OA).pdf` | déposé par la lane `myia-po-2024:CoursIA` le 2026-12-29 |
| **Intégrité** | `scripts/bibliography/check_bibliography_pdf_integrity.py` → **OK**, 31 p., 1,81 Mo | organe du dépôt, exécuté après dépôt |
| **Empreinte SHA-256** | `f7ad5cfd4c1a49d9…` (empreinte intégrale dans `Bibliographie-travaux/2026-12-29-provenance-distillations-35630-35631.csv`) | `hashlib` |

Le rayon choisi est `Consciousness/`, qui porte déjà le corpus psychédélique de la série F-Lens/LSD : Carhart-Harris et al. 2014 (théorie entropique), Varley et al. 2020 (dimension fractale du cortex sous LSD et psilocybine), Muthukumaraswamy et al. 2013, Pallavicini et al. 2019 (signatures spectrales), Mediano et al. 2024. Une publication qui n'a pas d'auteur dans son nom de fichier est **introuvable** : le nom porte donc « Ganado et al ».

## 2. La thèse de la revue (résumé de l'abstract, paraphrasé)

1. Le cadre classiquement dominant des psychédéliques — la **5-HT2A** — explique mal la diversité des effets rapportés.
2. Le **salvinorin A**, principe actif de *Salvia divinorum*, ouvre une voie **non sérotoninergique** : il est un **agoniste direct du récepteur opioïde kappa (KOR)**, et son effet est **désaturant**, lié à une signalisation « biaisée » β-arrestine.
3. Les psychédéliques classiques (LSD, psilocybine) engagent le système opioïde de façon **indirecte**, en aval de la 5-HT2A — avec des effets analgésiques et régulateurs de l'humeur via une modulation secondaire MOR/DOR.
4. La voie KOR du salvinorin A produit une **désensibilisation rapide**, une plasticité fonctionnelle transitoire et des effets dissociants, médiés par la **disruption thalamocorticale**, la **suppression dopaminergique mésolimbique** et la **fragmentation des grands réseaux**.
5. Le cadre pharmacologique ouvre des applications (dépression résistante aux traitements, dépendances, douleur chronique) et fournit un modèle de **ligands KOR biaisés** à concevoir.

## 3. Ce que la revue n'est pas

- **Ce n'est pas une source de données MEG ou EEG.** `MEG` et `EEG` apparaissent **trois fois chacun par sous-chaîne, deux fois chacun en frontière de mot** (§ 5.1). Les trois sous-chaînes sont : une mention en prose d'approches neuroimagerie d'autrui, une entrée de la **liste des abréviations**, et un **artefact de sous-chaîne** dans un nom d'auteur (`Niemegeers`, `van Steeg`) — la troisième tombe dès qu'on impose une frontière de mot. Aucune n'est une méthode, un protocole, un appareil ni une donnée.
- **Ce n'est pas une source de méthode pour #20463.** Aucune des quantités de la série F-Lens / Higuchi (dimension fractale, dimension de Higuchi, entropie, décodage, spectral, apprentissage automatique) n'y est calculée ni citée (§ 4).
- **Ce n'est pas une revue systématique** : la revue « synthétise des données précliniques et cliniques » (abstract) sans protocole de recherche documentaire explicite.

## 4. Recouvrement avec les méthodes de #20463 — comptes mesurés

Comptes **insensibles à la casse, par sous-chaîne**, sur le texte extrait du PDF archivé (121 657 caractères hors séparateurs de page).

| Méthode de #20463 | Occurrences | Verdict |
|---|---:|---|
| `higuchi` | 0 | absente |
| `fractal` | 0 | absente |
| `machine learning` | 0 | absente |
| `random forest` | 0 | absente |
| `decoding` | 0 | absent |
| `spectral` | 0 | absent |
| `fooof` | 0 | absent |
| `nimare` | 0 | absent |
| `lempel` | 0 | absent |
| `hfd` | 0 | absent |
| `entropy` | 0 | absent |

**Confirmé** : la revue n'emploie aucune des méthodes de #20463. Elle ne peut donc ni valider, ni répliquer, ni contredire une quantité de la série — elle ne parle pas le même langage.

## 5. Mesures de relecture

### 5.1 Fréquences (texte extrait du PDF archivé)

| Terme | Compte PDF (sous-chaîne) | Compte PDF (frontière de mot) | Compte de l'issue #35630 (extraction HTML) |
|---|---:|---:|---:|
| `salvinorin` | 153 | 153 | 175 |
| `kappa opioid` | 37 | 36 | 39 |
| `5-HT2A` | 30 | 29 | 30 |
| `BDNF` | 14 | 14 | 22 |
| `psilocybin` | 21 | 21 | 20 |
| `LSD` | 14 | 14 | 17 |
| `thalamocortical` | 12 | 12 | 16 |
| `TrkB` | 8 | 8 | 12 |
| `mTOR` | 7 | 7 | 11 |
| `mesolimbic` | 9 | 9 | 9 |
| `Carhart-Harris` | 5 | 5 | 5 |
| `Subramani` | 1 | 0 | 1 |
| `meg` | 3 | 2 | 3 |
| `eeg` | 3 | 2 | 3 |

Lecture : les trois lignes « frequency stable » sont `5-HT2A` (30), `mesolimbic` (9) et `Carhart-Harris` (5) ; `subramani`, `meg`, `eeg` tombent à 0 ou 2 dès qu'on impose une frontière de mot, parce que leurs occurrences sont des **sous-chaînes**. **Aucun compte de l'issue n'est contredit** ; les écarts vont dans le sens d'une extraction plus riche (HTML de l'éditeur : abstract, légendes de figures, index des abréviations, texte de référence).

### 5.2 Les trois occurrences à expliquer (précision sur « meg », « eeg », « subramani »)

- `meg` — ligne 569 : « …multimodal human neuroimaging approaches including fMRI, EEG, and MEG… » (recommandation de recherche future) ; ligne 585 : entrée `MEG` de la **liste des abréviations** ; ligne 639 : `Niemegeers` (**artefact de sous-chaîne**, dans une référence).
- `eeg` — ligne 569 : la même phrase en prose ; ligne 585 : entrée `EEG` de la liste des abréviations ; ligne 692 : `van Steeg` (**artefact de sous-chaîne**, dans une référence).
- `Subramani` — une seule occurrence, ligne 681 : `117. Siegel, J.S.; Subramanian, S.; Perry, D.; Kay, B.J.; Gordon, E.M.; Laumann, T.O.; … et al. Psilocybin desynchronizes the human b…`. C'est bien un **homonyme partiel** : rien dans la revue ne traite du travail de Subramani et al. (le papier LSD de #20463).

### 5.3 Où sont les cinq `Carhart-Harris`

Les cinq occurrences sont **dans la bibliographie** (lignes 600, 601, 602, 645, 649) et **aucune dans le corps du texte** : Carhart-Harris est cité comme auteur de travaux de neuroimagerie sous psychédéliques, pas comme interlocuteur de la thèse KOR.

## 6. Ce que ça dit pour #20463

- **Hypothèse discriminante, à lire comme hypothèse.** Deux voies, deux récepteurs : LSD et psilocybine par la **5-HT2A**, avec un engagement opioïde **indirect** et secondaire ; salvinorin A par le **KOR direct**, avec désensibilisation, disruption thalamocorticale, suppression mésolimbique et fragmentation des grands réseaux. Le couple (voie 5-HT2A, voie KOR) est un **axe de contraste pharmacologique** entre deux psychédéliques, pas une mesure.
- **Ce que la revue ne permet pas.** Aucun chiffre de la série F-Lens / Higuchi n'y est calculé ni cité ; il n'y a donc **ni réplication, ni comparaison chiffrée, ni calibration possible** entre la revue et #20463.
- **Ce que la revue peut lift.** Une **question** pour le grain ICT-36j (calibration MEG) : l'effet classiquement décrit pour la 5-HT2A (désynchronisation corticale) a-t-il un pendant KOR, lui aussi documenté en imagerie ? La revue cite le travail de Siegel et al. (2024) sur la désynchronisation sous psilocybine — c'est le point de contact réel avec #20463, et il est **bibliographique**, pas méthodologique.

## 7. Verdict

| Point | Verdict |
|---|---|
| Nature de la source | **CONFIRMÉ** — revue de synthèse, aucune donnée MEG/EEG propre |
| Absence de recouvrement méthodologique avec #20463 | **CONFIRMÉ** — 0 occurrence pour les 11 méthodes testées |
| Absence de doublon dans le gisement | **CONFIRMÉ** — aucun fichier `Ganado` / `salvinorin` / `Opioid` avant dépôt |
| Identité de la publication | **CONFIRMÉ** sur la première page (titre, 7 auteurs, DOI, licence, pagination) |
| Comptes de l'issue #35630 | **CONFIRMÉS pour tous les points structurants** ; écarts de fréquence expliqués par la méthode d'extraction (PDF vs HTML) — voir § 5.1 |
| Grain proposé (note LIGHT rattachée à #20463) | **RETENU** — ce document ; pas de carnet, pas de grain ICT-36x. Le grain de livraison est `MED/docs` pour sa re-mesure ; le document reste LIGHT (Statut en tête) |

**Rien n'est mesuré par nous au-delà des comptes de mots et de la relecture de la première page.** Aucune quantité de cette note ne doit être reprise comme un résultat de la série F-Lens.
