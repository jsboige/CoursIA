#!/usr/bin/env python3
"""La DECISION de la verification du SHA enregistre (#26364, tranche T7).

`scripts/notebook_tools/check_twin_parity.py` parle a git : il mesure les
empreintes COURANTES des carnets jumeaux (`git ls-tree` pour le blob SHA,
`git show` + `json.loads` pour l'empreinte de contenu) et, pour la
discrimination metadata-only, la joignabilite du blob enregistre
(`git rev-list --objects`). Il compare ces mesures a ce que le YAML
atteste et rend un VERDICT : `OK`, `MISMATCH` ou `NO_AUDIT`.

Ce module ne parle a PERSONNE : il calcule ce VERDICT a partir de donnees
recues en parametre, et rend une decision que l'organe applique.

Ce qui se DECIDE ici
---------------------
* le STATUT de la verification (`OK` / `MISMATCH` / `NO_AUDIT`) ;
* la TOLERANCE metadata-only (#20228) : un blob SHA qui a bouge sans que
  le contenu (cellules + outputs) ait bouge -- tampon `nb["metadata"]` pose
  ou retire -- n'est PAS un desaccord, il est signale a part
  (`metadata_only_sha`, tracable, non bloquant) ;
* la PORTE de la sonde de joignabilite : quelles cotes meritent la sonde
  git, et lesquelles ne la meritent pas (une sonde de plus, c'est un
  `git rev-list --objects` de plus) ;
* la FORME des messages (`mismatches`), leur ORDRE, et le fait qu'une
  empreinte COURANTE indisponible soit dite avec sa raison (absent de git /
  contenu illisible) plutot que silencieusement tronquee ;
* la FORME du verdict rendu (les cles et leur ordre).

Ce qui reste dans l'organe
--------------------------
* la MESURE : les `git ls-tree`, les `git show` et le `git rev-list` ;
* la LECTURE du registre (le dernier audit) et les cotes declarees ;
* les CODES DE SORTIE : ce module ne rend aucun code, il rend un verdict.

Un organe propose, il ne fait pas autorite : ce module ne dit pas quel
carnet est absent de git. `verify_recorded_sha` reste le seul a mesurer et
a appliquer le verdict.
"""
from __future__ import annotations

import dataclasses

#: Les deux raisons d'une empreinte COURANTE indisponible. Elles n'appellent
#: PAS le meme geste : restaurer un chemin (absent de git), ou re-executer le
#: carnet (present mais illisible). Le message doit les distinguer.
ABSENT_DE_GIT = "<indisponible : absent de git>"
ILLISIBLE = "<indisponible : fichier present, contenu illisible>"

#: Nombre de caracteres d'une empreinte rendue dans un message. Le SHA
#: complet (40 caracteres pour un blob git, 64 pour une empreinte de contenu)
#: noierait le message ; le prefixe suffit a identifier la valeur.
PREFIXE = 12


@dataclasses.dataclass(frozen=True)
class Mesures:
    """Les six empreintes COURANTES mesurees par l'organe a HEAD.

    `blob_*` : le git blob SHA du carnet (`None` si le carnet est absent de
    git a cette ref).

    `contenu_*` : le SHA-256 metadata-immune du carnet (#9399 volet c).
    `None` signifie soit « cote non declare », soit « carnet illisible a
    cette ref » -- c'est la presence du blob correspondant qui distingue les
    deux.
    """
    blob_python: str | None = None
    blob_csharp: str | None = None
    blob_rust: str | None = None
    contenu_python: str | None = None
    contenu_csharp: str | None = None
    contenu_rust: str | None = None


@dataclasses.dataclass(frozen=True)
class Ancetres:
    """La joignabilite des blobs ENREGISTRES, mesuree par l'organe.

    Pour chaque cote : le blob enregistre est-il encore joignable depuis
    HEAD ? La discrimination metadata-only (#20228) repose sur ce fait : un
    blob qui n'est plus joignable est un orphelin par squash (#11919), pas
    une derive de metadata.

    `None` = la sonde n'a pas ete lancee (la porte etait fermee : elle
    n'aurait rien appris, et elle coute un `git rev-list --objects`).
    """
    python: bool | None = None
    csharp: bool | None = None
    rust: bool | None = None


def _calc(sha: str | None, raison: str = ABSENT_DE_GIT) -> str:
    """Rend une empreinte courte, ou sa raison si elle est indisponible."""
    return sha[:PREFIXE] if sha is not None else raison


def _calc_contenu(contenu: str | None, blob: str | None) -> str:
    """Rend une empreinte de CONTENU, ou la raison de son indisponibilite.

    Le blob dit QUELLE raison : absent de git (blob `None`) ou present mais
    illisible (blob present, contenu `None`). Sans lui, les deux cas
    seraient indiscernables -- et n'appellent pas le meme geste.
    """
    return _calc(contenu, ABSENT_DE_GIT if blob is None else ILLISIBLE)


def _sonde_utile(
    contenu_enregistre: str | None,
    contenu_courant: str | None,
    blob_enregistre: str | None,
) -> bool:
    """La sonde de joignabilite de ce cote a-t-elle un sens ?

    Trois conditions, dans cet ordre :

    * le contenu ENREGISTRE existe (sinon la comparaison n'a pas de
      reference -- doctrine rename-aware #9473 : on ne compare pas ce qu'on
      ne peut pas comparer) ;
    * le contenu enregistre EGALE le contenu courant (le contenu
      pedagogique n'a pas bouge : fix de prose, re-execution) ;
    * le blob ENREGISTRE existe (sans lui, la sonde n'a rien a interroger).

    Le contenu METADATA-IMMUNE (#9399 volet c) est ce qui rend la
    discrimination possible : un tampon `nb["metadata"]` seul ne change pas
    l'empreinte de contenu, donc pas le contenu.
    """
    return (
        contenu_enregistre is not None
        and contenu_enregistre == contenu_courant
        and blob_enregistre is not None
    )


def porte_sonde_ancetre(
    audit: dict,
    mesures: Mesures,
) -> tuple[bool, bool, bool]:
    """Quelles cotes doivent faire l'objet d'une sonde de joignabilite ?

    Ordre : (python, csharp, rust). Un `False` = pas de sonde : elle
    n'apprendrait rien (le contenu a bouge, ou le blob n'est pas enregistre)
    et elle coute un `git rev-list --objects` sur tout l'historique.

    La sonde elle-meme reste dans l'organe (c'est un effet) ; la DECIDE de
    la poser reste ici.
    """
    return (
        _sonde_utile(
            audit.get("content_python_sha"), mesures.contenu_python,
            audit.get("python_sha"),
        ),
        _sonde_utile(
            audit.get("content_csharp_sha"), mesures.contenu_csharp,
            audit.get("csharp_sha"),
        ),
        _sonde_utile(
            audit.get("content_rust_sha"), mesures.contenu_rust,
            audit.get("rust_sha"),
        ),
    )


def _metadata_only(
    contenu_enregistre: str | None,
    contenu_courant: str | None,
    blob_enregistre: str | None,
    ancetre: bool | None,
) -> bool:
    """Le drift du blob est-il un drift METADATA-ONLY (#20228) ?

    Les trois conditions de la sonde (`_sonde_utile`) PLUS le fait que le
    blob enregistre soit encore joignable depuis HEAD.

    Un orphelin par squash reste donc rapporte : son blob n'est plus
    accessible depuis HEAD, il n'est donc pas un drift metadata-only et il
    EST rebaselinable (#11919).
    """
    return _sonde_utile(
        contenu_enregistre, contenu_courant, blob_enregistre
    ) and bool(ancetre)


def verdict_sans_audit(pair: dict) -> dict:
    """Le verdict d'une paire jamais attustee : rien a comparer.

    Ce n'est PAS un desaccord : c'est une absence de reference, qui se dit
    telle quelle. La forme est celle du contrat (trois cles) : le mode
    `--verify-recorded-sha` rend ces objets tels quels dans son JSON.
    """
    return {
        "name": pair.get("name", "?"),
        "status": "NO_AUDIT",
        "mismatches": [],
    }


def verdict_sha_enregistre(
    pair: dict,
    audit: dict,
    cotes: tuple,
    mesures: Mesures,
    ancetres: Ancetres,
) -> dict:
    """Le verdict de la verification du SHA enregistre, et sa forme exacte.

    `pair` : l'entree du registre (nom, famille, niveau de parite).
    `audit` : le dernier enregistrement d'audit de la paire.
    `cotes` : les cotes DECLAREES `(python, csharp, rust)` ; un cote non
    declare vaut `None`.
    `mesures` : les six empreintes COURANTES mesurees par l'organe.
    `ancetres` : les trois faits de joignabilite des blobs enregistres.

    Rend le dictionnaire du verdict : `status` (`OK` / `MISMATCH`),
    `mismatches` (les messages, dans l'ordre), `metadata_only_sha` (les
    cotes en derive metadata-only), les empreintes courantes et
    enregistrees.
    """
    # Seul le cote RUST conditionne une comparaison : une paire
    # Python+Rust (`ru`) compare le troisieme jumeau, une paire
    # Python+C# ne le peut pas. Les cotes Python et C# se comparent
    # toujours -- une empreinte C# residuelle dans l'audit d'une paire sans
    # cote C# est un desaccord, pas une absence.
    ru = cotes[2]
    name = pair.get("name", "?")

    # SHA enregistres dans le YAML (forme append-only ou legacy, l'organe
    # normalise les deux).
    rec_py = audit.get("python_sha")
    rec_cs = audit.get("csharp_sha")
    rec_ru = audit.get("rust_sha")
    rec_cpy = audit.get("content_python_sha")
    rec_ccs = audit.get("content_csharp_sha")
    rec_cru = audit.get("content_rust_sha")

    cur_py = mesures.blob_python
    cur_cs = mesures.blob_csharp
    cur_ru = mesures.blob_rust
    cur_cpy = mesures.contenu_python
    cur_ccs = mesures.contenu_csharp
    cur_cru = mesures.contenu_rust

    # Drift metadata-only (#20228) : le blob SHA a bouge -- un tampon
    # `nb["metadata"]` (kernelspec, cost, papermill) pose ou retire -- sans
    # que le contenu pedagogique (cellules + outputs) ait bouge. Le design
    # exige que ce cas NE fasse PAS rougir le gate (#9399 critere 2 ; cf
    # docstring de `_content_sha` : « un tampon `metadata.cost` seul ne
    # porte aucune divergence pedagogique et ne doit PAS faire rougir le
    # gate », faux positifs Sudoku-08/14 BDD du 2026-08-04). Coherence avec
    # `--update`, qui le refuse deja comme no-op : sans cette tolerance, les
    # deux modes se contredisaient -- `verify` disait « incoherent » quand
    # `update` disait « rien a faire », et AUCUN geste ne pouvait eteindre
    # l'avertissement.
    py_meta_only = _metadata_only(
        rec_cpy, cur_cpy, rec_py, ancetres.python)
    cs_meta_only = _metadata_only(
        rec_ccs, cur_ccs, rec_cs, ancetres.csharp)
    ru_meta_only = _metadata_only(
        rec_cru, cur_cru, rec_ru, ancetres.rust)

    mismatches: list[str] = []
    metadata_only_sha: list[str] = []

    # Comparaison sur les blob SHA : compare stricte, sauf drift
    # metadata-only.
    if rec_py is not None and rec_py != cur_py:
        if py_meta_only:
            metadata_only_sha.append("python_sha")
        else:
            mismatches.append(
                f"python_sha: recorded={rec_py[:PREFIXE]} "
                f"calculated={_calc(cur_py)}"
            )
    if rec_cs is not None and rec_cs != cur_cs:
        if cs_meta_only:
            metadata_only_sha.append("csharp_sha")
        else:
            mismatches.append(
                f"csharp_sha: recorded={rec_cs[:PREFIXE]} "
                f"calculated={_calc(cur_cs)}"
            )
    # Comparaison sur les content_sha : on SKIP si recorded=None (migration
    # progressive post-volet-(c) ; les paires legacy n'ont pas encore ces
    # champs). Une comparaison `None != cur_cpy` serait un faux positif de
    # masse (cf doctrine rename-aware #9473 -- tolerer les absences
    # transitoires sur les champs ajoutes apres coup).
    if rec_cpy is not None and rec_cpy != cur_cpy:
        mismatches.append(
            f"content_python_sha: recorded={rec_cpy[:PREFIXE]} "
            f"calculated={_calc_contenu(cur_cpy, cur_py)}"
        )
    if rec_ccs is not None and rec_ccs != cur_ccs:
        mismatches.append(
            f"content_csharp_sha: recorded={rec_ccs[:PREFIXE]} "
            f"calculated={_calc_contenu(cur_ccs, cur_cs)}"
        )
    # Cote rust optionnel (#27098 organe 1) : memes comparaisons, seulement si
    # la paire declare le troisieme jumeau ET que l'audit l'a atteste (rec non
    # None) -- une paire `rust:` dont l'audit n'a pas d'empreinte rust reste
    # du ressort de check_pair (no_baseline), pas un mismatch de valeur.
    if ru and rec_ru is not None and rec_ru != cur_ru:
        if ru_meta_only:
            metadata_only_sha.append("rust_sha")
        else:
            mismatches.append(
                f"rust_sha: recorded={rec_ru[:PREFIXE]} calculated={_calc(cur_ru)}"
            )
    if ru and rec_cru is not None and rec_cru != cur_cru:
        mismatches.append(
            f"content_rust_sha: recorded={rec_cru[:PREFIXE]} "
            f"calculated={_calc_contenu(cur_cru, cur_ru)}"
        )

    return {
        "name": name,
        "family": pair.get("family", "?"),
        "parity_level": pair.get("parity_level", "?"),
        "status": "MISMATCH" if mismatches else "OK",
        "mismatches": mismatches,
        "metadata_only_sha": metadata_only_sha,
        "current_python_sha": cur_py,
        "current_csharp_sha": cur_cs,
        "current_rust_sha": cur_ru,
        "current_content_python_sha": cur_cpy,
        "current_content_csharp_sha": cur_ccs,
        "current_content_rust_sha": cur_cru,
        "recorded_python_sha": rec_py,
        "recorded_csharp_sha": rec_cs,
        "recorded_rust_sha": rec_ru,
        "recorded_content_python_sha": rec_cpy,
        "recorded_content_csharp_sha": rec_ccs,
        "recorded_content_rust_sha": rec_cru,
    }
