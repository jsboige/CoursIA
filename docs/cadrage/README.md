# Cadrage — index des documents épistémiques

> REFERENCE — vivante — dernière révision 2026-12-31

> Issue [#17525](https://github.com/jsboige/CoursIA/issues/17525) · règle d'agrégation par **communauté interlocutrice**, pas par texte externe. Le nom du document porte sa **relation** (`-lens`, `-dialogue`, `-position`, `-self-audit`, `-armature`).

Ce répertoire rassemble les documents qui positionnent le dépôt face à un texte externe (déclarations, manifestes, consensus) ou face à un courant de pensée qui irrigue plusieurs séries. Chaque document entre comme **section** du document de sa communauté ; il gagne un fichier propre seulement s'il change une pratique ou un gate que le document de communauté ne peut pas porter.

Une **veille** (texte connu et non traité) figure dans le tableau comme une ligne à part entière — un texte non traité est un ligne explicite, pas un oubli.

## Tableau agrégateur

| Communauté interlocutrice | Document | Relation | Textes rattachés | Statut |
|---|---|---|---|---|
| Communauté mathématique | [`leiden-declaration-position.md`](leiden-declaration-position.md) | position | Déclaration de Leiden (2026), SAIR Open Models | traité |
| Autorité morale | [`magnifica-humanitas-dialogue.md`](magnifica-humanitas-dialogue.md) | dialogue | *Magnifica Humanitas* (Léon XIV, 2026) | traité (migré #19283, 2026-10-08) |
| Recherche en sûreté de l'IA | [`singapore-consensus-self-audit.md`](singapore-consensus-self-audit.md) | self-audit | *2026 Singapore Consensus* (R11, Casper et al.) | traité (#16757, recadré arc C #17528) |
| Recherche en sûreté de l'IA — veille | — | veille | *International AI Safety Report 2026* (arXiv 2602.21012) et ses deux *Key Updates* | non traité |
| Recherche en sûreté de l'IA — veille | — | veille | *Towards Guaranteed Safe AI* | non traité (#16761) |
| Science ouverte et évaluation | — (section de Leiden tant qu'il n'y a pas de pratique propre) | section | UNESCO Open Science, FAIR, DORA | traité (section du document Leiden) |
| Constructeurs de l'IA de frontière | [`frontier-labs-position.md`](frontier-labs-position.md) | position | *Machines of Loving Grace* (2024) et *The Adolescence of Technology* (2026), Dario Amodei | publié, document vivant (#21702, chantier #35148) |
| Constructeurs de l'IA de frontière — veille | — | veille | Constitution de Claude (Anthropic, 2026) | non traité |
| Fondateurs de la discipline | [`aima-armature.md`](aima-armature.md) | armature | AIMA 4e, textes de position des auteurs, position « benchmark-driven AI » (ICML 2026) | traité (#17541) |
| Recherche et politiques éducatives | [Quand un dépôt devient-il un curriculum ?](curriculum-unesco-self-audit.md) | self-audit | *Dix clés pour repenser le curriculum* (Opertti, BIE-UNESCO) et présentation institutionnelle du curriculum (UNESCO) | traité ; mise à l’épreuve en séance proposée |
| Lecture interne transversale | [`grothendieckian-lens.md`](grothendieckian-lens.md) | lens | — | traité (clé de lecture) |

## Règles d'agrégation

1. **Un document par communauté interlocutrice.** Une nouvelle déclaration entre comme section du document de sa communauté. Un texte gagne un fichier propre s'il change une pratique ou un gate que le document de communauté ne peut pas porter.
2. **La relation est encodée dans le nom.** `-lens` (clé de lecture), `-dialogue` (échange avec une autorité morale), `-position` (engagement mesurable), `-self-audit` (audit du dépôt par un texte externe), `-armature` (socle technique). Une relation nouvelle se nomme avant d'écrire.
3. **Un auteur n'est pas une communauté.** Ses textes de position vont au document de la communauté concernée. Ses résultats techniques vont dans les séries, par un organe que la série exécute — pas par une citation dans le cadrage. Un même auteur peut apparaître à plusieurs endroits ; c'est l'index qui rend ces liens visibles.

## Migration par tranches (cf #17525)

- **Tranche 1** : Singapore entre dans `docs/cadrage/` directement (#16757), et le répertoire naît avec son index. Recadrage en position publique gagée sur artefacts livré le 2026-11-05 (arc C de #17528, exigé par le `[CLOSURE PREFLIGHT]` du 04/11).
- **Tranche 2** : `leiden-declaration-position.md` et `grothendieckian-lens.md` migrent après merge de #17495 et #17467 — **faite** (préconditions satisfaites le 27/09 ; migration + retablissement des liens entrants livres).
- **Tranche 3** : `magnifica-humanitas-dialogue.md` migre — **livrée 2026-10-08** (#19283, racine `docs/` → `cadrage/`, 4 liens entrants réparés).

## Voir aussi

- `docs/README.md` — index général de la documentation du dépôt
- `docs/PARCOURS.md` — schéma maturité 3 axes (#8051)
- [`relecture-specialistes.md`](relecture-specialistes.md) — accueil d'un relecteur extérieur : page d'accueil, pas un texte de cadrage, donc hors du sommaire ci-dessus
- `docs/audit/` — audits cross-famille
