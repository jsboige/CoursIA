"""Comparaison inter-tailles de la chaine d'etiquetage humour (ICT-35, #20299).

La regle de #20299 impose qu'une experience sur un phenomene complexe soit
stratefiee par taille de modele : meme mesure, meme protocole, memes graines,
et une lecture qui dise si le phenomene **change de nature** avec la taille,
pas seulement d'amplitude. Ce module rend cette lecture **recalculable** a
partir des artefacts de la chaine (`scripts/run_humor_llm_chain.py`), comme
`ict/stratification.py` le fait pour ICT-25a : les nombres publies sont
rederives des artefacts, donc un artefact regenere les fait deriver au lieu de
laisser la prose intacte.

Trois refus explicites, qui sont le contenu du module :

1. **Aucune agregation entre tailles.** Une moyenne unique sur les paliers
   effacerait exactement l'effet mesure (l'accord avec la reference croit ou
   s'effondre selon la taille). La sortie ne porte que des lignes par palier,
   et aucune fonction n'agrege les paliers entre eux -- il n'y a pas d'appel
   possible par erreur.
2. **Aucune comparaison de protocole.** Deux paliers ne sont comparables que
   si le meme protocole les a produits : meme graine, meme version de prompt,
   meme temperature, meme `top_p`, meme budget de tokens. Sinon le module
   leve au lieu de comparer des mesures faites sous des protocoles differents.
3. **Aucune population appariee en silence.** L'accord avec la reference est
   mesure sur des items precis ; si les paliers ne portent pas **le meme
   ensemble d'items**, le module leve au lieu d'apparier au hasard. Il leve
   aussi si les **bras** (paraphrases, CC0) ont ete dimensionnes
   differemment : meme ensemble d'items, mais pas meme population totale --
   l'auto-accord et le cout y porteraient sur des bras differents. Un palier
   dont l'artefact manque sort ``non_atteint`` avec sa raison, jamais un zero.

La lecture "nature vs amplitude" repose sur deux grandeurs mesurees :

* ``rho`` — correlation de rang de Spearman entre la **distribution predite**
  et la **distribution de reference** sur les cinq categories de la taxonomie :
  elle dit si le *profil* du modele sur le phenomene garde sa forme ;
* ``degenerate`` — part du label modal dans les predictions : au-dela de
  ``DEGENERATE_SHARE``, le modele ne discrimine plus, il repond une seule
  categorie (le phenomene a disparu du modele, il ne s'est pas deplace).

Un palier est dit **de nature** quand le profil s'inverse (``rho <= 0``) ou
que l'accord change de signe (``kappa < 0``) ; **d'amplitude** quand le
profil se conserve et que seul le niveau d'accord bouge. Les paliers
atteints sont compares au palier de tete ; le module ne compare pas deux
paliers entre eux sans passer par la tete.

La **taille d'un palier se lit au modele servi** (``trace.served_models``),
jamais au nom de son fichier : une etiquette de fichier peut nommer un rung que
la campagne n'a pas mesure (constat du 05/12 : un artefact ``..._27b.json`` dont
la trace sert ``qwen3.6-35b-a3b``). ``trace.model_asked`` est le modele
**demande**, pas le modele servi : quand il n'appartient pas a la liste servie,
l'artefact ne dit plus de quel modele il parle et le comparateur refuse
(``ProvenanceMismatch``) au lieu d'attribuer la mesure au modele demande
(#31142). Une trace sans liste servie porte une provenance ``non etablie``, et
le rapport le dit. Le rapport porte donc une table de couverture de l'echelle,
ou chaque rung sans artefact sort ``non atteint`` **avec sa raison** et figure
aussi dans ``non_atteints``.

Usage (le palier de tete en dernier ; la variante de graine ``_seed2`` ne doit
pas entrer dans la comparaison, son protocole different la fait refuser) :

    python -m ict.humor_scales \\
        ict/results/humor_llm_chain_20299_0p8b.json \\
        ict/results/humor_llm_chain_20299_4b.json \\
        ict/results/humor_llm_chain_20299_35b_a3b.json --markdown

**La garde de non-ecrasement (#35334).** Le rapport des paliers
``ict/results/humor_llm_chain_scales_20299.md`` est **tenu a la main** : il
porte une lecture redactee (la section « Variante de graine », comparee au
rejeu de graine du palier 0.8B) que cet organe ne sait pas produire, et le
regenerer effacerait **54 lignes** de prose commitee. Le fichier porte donc la
sentinelle ``SENTINELLE_TENU_A_LA_MAIN`` en tete, et l'organe **refuse de
l'ecraser** -- il dit le chemin et le nombre de lignes qui auraient disparu,
et sort en code 3 sans rien ecrire.

C'est pourquoi le rapport se regenere **par l'organe**, qui ecrit le fichier
lui-meme :

    python -m ict.humor_scales \\
        ict/results/humor_llm_chain_20299_0p8b.json \\
        ict/results/humor_llm_chain_20299_2b.json \\
        ict/results/humor_llm_chain_20299_4b.json \\
        ict/results/humor_llm_chain_20299_35b_a3b.json \\
        --markdown-fichier ict/results/humor_llm_chain_scales_20299.md

Une redirection shell (``> rapport.md``) **contourne** cette garde : elle
n'ecrit que sur stdout, l'organe ne voit donc pas la cible. Le garde vaut
pour le chemin d'ecriture de l'organe ; la redirection reste un geste
manuel, dont l'effet est mesurable (54 lignes de prose perduees).

Le mode ``--stabilite`` mesure, pour un **meme** palier, l'ecart entre deux
runs de meme protocole : c'est la largeur de la mesure, et elle se lit avant
de lire un nombre. Il refuse tout ce qui n'est pas comparable (modele
different, population differente, protocole different sur un champ autre que
la graine) et il nomme le **regime** de l'ecart : a temperature 0 la
generation est gloutonne, la graine ne pilote donc pas la sortie, et l'ecart
mesure est celui du service -- pas celui d'un tirage :

    python -m ict.humor_scales --stabilite \\
        ict/results/humor_llm_chain_20299_0p8b.json \\
        ict/results/humor_llm_chain_20299_0p8b_seed2.json --markdown
"""

from __future__ import annotations

import argparse
import difflib
import json
import math
import re
import statistics
import sys
from pathlib import Path
from typing import Any, Mapping, Sequence

#: Champs de protocole qui doivent etre identiques entre paliers : sans cela,
#: la comparaison porte sur deux experiences differentes.
PROTOCOL_FIELDS = ("seed", "prompt_version", "temperature", "top_p", "max_tokens")

#: Champs de **regime de chargement** : ce que le service a fait du modele
#: (moteur, organe, dtype, quantification, device). Le protocole controle
#: ci-dessus ne les couvre pas -- comparer deux paliers ne dit rien de leur
#: regime -- et les artefacts anterieurs ne les portent pas dans leur trace.
#: Constat du 28/12/2026 (lane myia-ai-01:CoursIA-2) : les paliers 0.8B / 4B /
#: 35B-A3B ont ete mesures contre un endpoint vLLM, le palier 2B contre
#: `scripts/serve_local_chat.py` (transformers, bfloat16), sur quatre sessions
#: de service distinctes (ports 5003 / 5004 / 5005 / 5002).
SERVING_FIELDS = ("engine", "organ", "dtype", "quantization", "device")

#: Au-dela de cette part du label modal, le modele ne discrimine plus.
DEGENERATE_SHARE = 0.8

#: Echelle de tailles du phenomene (#20299), en milliards de parametres. La
#: couverture se lit contre ces rungs, pas contre les fichiers presents : c'est
#: ce qui rend visible un rung nomme par une etiquette mais jamais mesure.
LADDER_B = (0.8, 2.0, 4.0, 9.0, 27.0, 35.0)

#: Premier jeton de taille d'un identifiant de modele (``qwen3.6-35b-a3b`` ->
#: 35). Le ``3`` de ``qwen3.6`` n'est pas un jeton de taille : il n'est pas
#: suivi de ``b``.
_SIZE_TOKEN = re.compile(r"(\d+(?:\.\d+)?)b", re.IGNORECASE)

#: En-tete de l'annotateur principal (celui qui porte l'accord avec la
#: reference) dans les mesures de la chaine.
PRIMARY_SUFFIX = ":p1 vs reference"

#: En-tete de l'annotateur de controle (rubric inverse) dans les mesures de
#: la chaine.
CONTROL_SUFFIX = ":p2 vs reference"

#: Champs de protocole qui doivent etre identiques pour qu'une mesure de
#: **stabilite** entre deux runs ait un sens : la seule graine peut differer.
#: Un ecart sur l'un de ces champs rendrait l'ecart mesure inexpliquable.
CHAMPS_STABILITE = ("prompt_version", "temperature", "top_p", "max_tokens")

#: Sentinelle de la **garde de non-ecrasement** (#35334). Un rapport qui porte
#: ce **jeton** est **tenu a la main** : il porte une lecture redactee que
#: l'organe ne sait pas produire (la section « Variante de graine » du
#: rapport des paliers), donc le regenerer effacerait de la prose commitee.
#: L'organe refuse alors de l'ecrire et dit ce qui aurait disparu. Le jeton
#: est cherche dans tout le fichier : la declaration peut le porter dans un
#: commentaire (invisible au rendu) suivi de l'explication, en tete de page.
SENTINELLE_TENU_A_LA_MAIN = "ICT:MAIN-PARTE-MAINS"

#: Code de sortie du refus d'ecrasement : distinct du refus de comparaison
#: (2) et de l'absence d'artefact (1), pour qu'un appelant sache que rien
#: n'a ete ecrit et que le rapport est intact.
CODE_REFUS_ECRASEMENT = 3


class ProtocolMismatch(RuntimeError):
    """Deux paliers n'ont pas ete produits sous le meme protocole."""


class PopulationMismatch(RuntimeError):
    """Deux paliers ne portent pas le meme ensemble d'items."""


class StabilityMismatch(RuntimeError):
    """Deux runs ne sont pas comparables pour une mesure de stabilite."""


class ProvenanceMismatch(RuntimeError):
    """Le modele demande n'appartient pas aux modeles que le service a servis.

    La taille d'un palier se lit au modele **servi** : quand la trace sert une
    autre liste que le modele demande, l'artefact ne dit plus de quel modele il
    parle, et la mesure ne s'attribue a aucun rung (#31142).
    """


def _load(path: str | Path) -> dict:
    with open(path, encoding="utf-8") as handle:
        return json.load(handle)


def _spearman(xs: Sequence[float], ys: Sequence[float]) -> float | None:
    """Correlation de rang de Spearman, rangs d'egalite averages.

    Renvoie ``None`` si l'une des deux suites est constante (le rang n'y est
    pas defini) -- l'appelant traite alors l'absence de correlation comme une
    information, jamais comme un zero.
    """

    def ranks(values: Sequence[float]) -> list[float]:
        order = sorted(range(len(values)), key=lambda i: values[i])
        out = [0.0] * len(values)
        i = 0
        while i < len(order):
            j = i
            while j + 1 < len(order) and values[order[j + 1]] == values[order[i]]:
                j += 1
            moyenne = (i + j) / 2.0 + 1.0
            for k in range(i, j + 1):
                out[order[k]] = moyenne
            i = j + 1
        return out

    if len(xs) != len(ys) or not xs:
        return None
    rx, ry = ranks(xs), ranks(ys)
    if len(set(rx)) == 1 or len(set(ry)) == 1:
        return None
    mx, my = statistics.fmean(rx), statistics.fmean(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(
        sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry)
    )
    if den == 0:
        return None
    return num / den


def _entry(measure: Mapping[str, Any] | None, suffix: str) -> dict | None:
    """L'entrée de mesure dont la cle se termine par ``suffix``."""
    if not measure:
        return None
    for key, value in measure.items():
        if isinstance(value, dict) and key.endswith(suffix):
            return value
    return None


def _p_exact_diagonale(
    confusion: Mapping[str, Mapping[str, int]] | None,
    categories: Sequence[str] | None,
) -> dict | None:
    """La queue exacte de la diagonale sous le nul par permutation, sans tirage.

    Sous ce nul, le bras B est redistribue au hasard sur les items et les deux
    marges restent fixees. A marges fixees, le kappa est une fonction monotone
    de la diagonale : la queue exacte de la diagonale **est** la queue exacte
    du kappa. Le compte est obtenu par programmation dynamique sur les
    etiquettes, donc sans bruit de Monte-Carlo : c'est la mesure qui manquait
    a un simple franchissement du p95 d'une bande de 200 tirages (#31142).

    Le nombre d'affectations rendu (``n_affectations``) vaut ``n!`` : les
    items sont traites comme distincts, ce qui ne change pas le rapport.
    """
    if not confusion or not categories:
        return None
    cats = list(categories)
    lignes = [sum(int((confusion.get(a) or {}).get(b, 0)) for b in cats) for a in cats]
    colonnes = [sum(int((confusion.get(a) or {}).get(b, 0)) for a in cats) for b in cats]
    observee = sum(int((confusion.get(a) or {}).get(a, 0)) for a in cats)
    n = sum(lignes)
    if n == 0 or sum(colonnes) != n:
        return None

    # etat : (creneaux restants par groupe d'etiquette A[, diagonale atteinte])
    etats: dict[tuple[tuple[int, ...], int], int] = {(tuple(lignes), 0): 1}
    for colonne, effectif in enumerate(colonnes):
        if effectif == 0:
            continue
        suivant: dict[tuple[tuple[int, ...], int], int] = {}
        for (reste, diagonale), poids in etats.items():
            pile = [(0, reste, 0, 1, diagonale)]
            while pile:
                groupe, courants, places, multiplicateur, diag = pile.pop()
                if groupe == len(cats):
                    if places == effectif:
                        cle = (tuple(courants), diag)
                        suivant[cle] = (
                            suivant.get(cle, 0) + poids * multiplicateur * math.factorial(effectif)
                        )
                    continue
                for pris in range(min(courants[groupe], effectif - places) + 1):
                    modifies = courants[:groupe] + (courants[groupe] - pris,) + courants[groupe + 1 :]
                    pile.append(
                        (
                            groupe + 1,
                            modifies,
                            places + pris,
                            multiplicateur * math.comb(courants[groupe], pris),
                            diag + (pris if groupe == colonne else 0),
                        )
                    )
        etats = suivant

    total = sum(etats.values())
    if not total:
        return None
    queue = sum(p for (_reste, diag), p in etats.items() if diag >= observee)
    return {
        "n": n,
        "diagonale_observee": observee,
        "queue": queue,
        "n_affectations": total,
        "p_exact": queue / total,
        "methode": "permutation a marges fixees, enumeration exacte (sans tirage)",
    }


def palier(artifact: Mapping[str, Any]) -> dict:
    """Les grandeurs d'un palier, lues dans son artefact de chaine.

    L'artefact est le rapport du runner (`--results`) : les mesures y sont
    indexees par annotateur (`...:p1 vs reference`) et par corpus
    (`self_agreement_banc`, `self_agreement_cc0`).
    """
    measures = artifact.get("measures") or {}
    trace = artifact.get("trace") or {}
    vs_ref = _entry(measures.get("vs_reference_banc"), PRIMARY_SUFFIX)
    self_banc = measures.get("self_agreement_banc") or {}
    self_cc0 = measures.get("self_agreement_cc0") or {}
    predicted = measures.get("predicted_distribution") or {}
    reference = measures.get("reference_distribution") or {}
    token_cost = measures.get("token_cost") or {}

    labels = list(vs_ref.get("categories") or sorted(predicted) or [])
    modal = max(predicted.values(), default=0)
    total = sum(predicted.values())
    # Le profil n'est compare que sur le **support** (categories non nulles
    # dans l'une ou l'autre distribution) : comparer les cinq categories de la
    # taxonomie ferait dominer par les zeros a egalite le rang, et une
    # inversion sur les deux categories reellement portees deviendrait
    # invisible (rho ~ 0,87 sur un profil inverse).
    support = [
        label
        for label in labels
        if predicted.get(label, 0) or reference.get(label, 0)
    ]
    rho = None
    if len(support) >= 2:
        xs = [predicted.get(label, 0) for label in support]
        ys = [reference.get(label, 0) for label in support]
        rho = _spearman(xs, ys)

    servis = [m for m in (trace.get("served_models") or []) if isinstance(m, str)]
    demandes = trace.get("model_asked")
    # La provenance est **servie** quand la trace nomme ce que le service a
    # reellement servi ; elle est **non etablie** quand la trace ne le nomme
    # pas. Dans le second cas la taille se lit au modele demande, et le rapport
    # doit le dire au lieu de l'appeler « servi » (#31142).
    provenance = "servie" if servis else "non etablie"

    # Regime de chargement : lu, pas exige. Un artefact anterieur ne le
    # porte pas -- l'absence se dit, elle ne se cache pas.
    regime = trace.get("serving") or {}
    regime_connu = any(regime.get(champ) for champ in SERVING_FIELDS)

    return {
        "model": demandes,
        "served_models": servis,
        "served_model": servis[0] if len(set(servis)) == 1 else None,
        "provenance": provenance,
        "provenance_coherente": (not servis) or (demandes in servis),
        "base_url": trace.get("base_url"),
        "protocole": {champ: trace.get(champ) for champ in PROTOCOL_FIELDS},
        "serving": {champ: regime.get(champ) for champ in SERVING_FIELDS},
        "serving_connu": regime_connu,
        "n_items": measures.get("n_items"),
        "n_records": measures.get("n_records"),
        "kappa_vs_reference": (vs_ref or {}).get("kappa"),
        "n_vs_reference": (vs_ref or {}).get("n"),
        "interpretation_vs_reference": (vs_ref or {}).get("interpretation"),
        "items": list((vs_ref or {}).get("items") or []),
        "kappa_self_banc": self_banc.get("kappa"),
        "n_self_banc": self_banc.get("n"),
        "chance_p95_banc": (self_banc.get("chance_band") or {}).get("p95"),
        "above_chance_banc": self_banc.get("above_chance_p95"),
        # La bande nulle n'est qu'un echantillon de 200 tirages : la queue
        # exacte se calcule depuis la matrice de confusion, sans tirage.
        "banc_exact": _p_exact_diagonale(
            self_banc.get("confusion"), self_banc.get("categories")
        ),
        "kappa_self_cc0": self_cc0.get("kappa"),
        "n_self_cc0": self_cc0.get("n"),
        "chance_p95_cc0": (self_cc0.get("chance_band") or {}).get("p95"),
        "above_chance_cc0": self_cc0.get("above_chance_p95"),
        "predicted_distribution": predicted,
        "reference_distribution": reference,
        "modal_label_share": (modal / total) if total else None,
        "degenerate": bool(total) and (modal / total) >= DEGENERATE_SHARE,
        "rho_profil": rho,
        "tokens_par_item": token_cost.get("mean_total_tokens_per_item"),
        "total_tokens": token_cost.get("total_tokens"),
    }


def _check_protocole(tete: Mapping[str, Any], autre: Mapping[str, Any]) -> None:
    for champ in PROTOCOL_FIELDS:
        a, b = tete["protocole"].get(champ), autre["protocole"].get(champ)
        if a != b:
            raise ProtocolMismatch(
                f"protocole different sur {champ!r} : tete={a!r} vs {autre['model']!r}={b!r}"
            )


def _check_provenance(etiquette: str, palier_lu: Mapping[str, Any]) -> None:
    """Refuse un palier dont le modele demande n'est pas un modele servi.

    C'est le mutant de #31142 : `served_models` remplace par une autre taille,
    `model_asked` inchange. Le rapport continuait d'attribuer la mesure au
    modele demande tout en publiant la liste servie, c'est-a-dire en
    s'auto-contredisant sans bruit. La liste servie fait foi ; un desaccord
    n'est pas une reserve a afficher, c'est une provenance inconnue.
    """
    if palier_lu.get("provenance_coherente", True):
        return
    raise ProvenanceMismatch(
        f"provenance incoherente pour {etiquette!r} : modele demande "
        f"{palier_lu.get('model')!r}, modeles servis {list(palier_lu.get('served_models') or [])!r}"
        " -- la taille d'un palier se lit au modele servi, la mesure n'est"
        " attribuable a aucun rung"
    )


def _check_population(tete: Mapping[str, Any], autre: Mapping[str, Any]) -> None:
    if set(tete["items"]) != set(autre["items"]):
        manque = sorted(set(tete["items"]) - set(autre["items"]))[:5]
        raise PopulationMismatch(
            f"populations differentes : {len(autre['items'])} items contre "
            f"{len(tete['items'])} pour la tete (exemples manquants : {manque})"
        )
    # Meme ensemble d'items, mais pas meme population totale : les bras
    # CC0 / paraphrase ont ete dimensionnes differemment. La mesure de
    # reference porte sur les memes items, mais l'auto-accord et le cout
    # portent sur des bras differents -- les melanger dans une meme
    # comparaison produirait une lecture qui ne correspond a aucun protocole.
    # Mesure sur donnees reelles : l'artefact commite `humor_llm_chain_c26911`
    # porte 105 items / 145 enregistrements, lappareil de ce lot 95 / 125.
    if (tete["n_items"], tete["n_records"]) != (autre["n_items"], autre["n_records"]):
        raise PopulationMismatch(
            f"bras de population differents : tete={tete['n_items']} items / "
            f"{tete['n_records']} enregistrements, {autre['model']!r}="
            f"{autre['n_items']} items / {autre['n_records']} enregistrements"
        )


def comparer(artifacts: Sequence[tuple[str, Mapping[str, Any]]]) -> dict:
    """Compare les paliers a la tete ; renvoie le rapport.

    ``artifacts`` est une suite de ``(etiquette, artefact)`` ; la tete est le
    dernier element. Les paliers dont l'artefact est absent sont listes en
    ``non_atteints`` avec leur raison -- jamais avec un zero.
    """
    if not artifacts:
        raise ValueError("aucun artefact a comparer")
    tete_etiquette, tete_artifact = artifacts[-1]
    tete = palier(tete_artifact)
    lignes = []
    for etiquette, artifact in artifacts:
        courant = palier(artifact)
        _check_provenance(etiquette, courant)
        ligne = {"etiquette": etiquette, **courant}
        if etiquette != tete_etiquette:
            _check_protocole(tete, courant)
            _check_population(tete, courant)
            kappa_tete, kappa = tete["kappa_vs_reference"], courant["kappa_vs_reference"]
            if courant["degenerate"]:
                ligne["lecture"] = "NATURE"
                ligne["motif"] = (
                    f"le modele ne discrimine plus : {courant['modal_label_share']:.0%} "
                    "des predictions portent un seul label"
                )
            elif (rho := courant["rho_profil"]) is not None and rho <= 0:
                ligne["lecture"] = "NATURE"
                ligne["motif"] = f"le profil du modele s'inverse sur la taxonomie (rho={rho:.2f})"
            elif kappa is not None and kappa_tete is not None and kappa < 0:
                ligne["lecture"] = "NATURE"
                ligne["motif"] = "l'accord avec la reference change de signe"
            else:
                ligne["lecture"] = "AMPLITUDE"
                delta = None
                if kappa is not None and kappa_tete is not None:
                    delta = kappa - kappa_tete
                ligne["motif"] = (
                    f"le profil se conserve (rho={courant['rho_profil']:.2f}), "
                    f"l'accord passe de {kappa_tete:.3f} a {kappa:.3f}"
                    if courant["rho_profil"] is not None
                    and kappa is not None and kappa_tete is not None
                    else "profil non defini (distribution constante)"
                )
                ligne["delta_kappa_vs_tete"] = delta
        else:
            ligne["lecture"] = "TETE"
            ligne["motif"] = "palier de tete de la comparaison"
        lignes.append(ligne)

    rapport = {
        "tete": tete_etiquette,
        "tete_model": tete["model"],
        "paliers": lignes,
        "regimes": {
            ligne["etiquette"]: _resume_serving(ligne) for ligne in lignes
        },
        "regles": {
            "aggregation_inter_tailles": "aucune -- la sortie ne porte que des lignes par palier",
            "comparaison_de_protocole": "refus si graine, version de prompt, temperature, "
            "top_p ou budget de tokens different",
            "regime_de_chargement": "le regime (moteur, dtype, quantification, device) "
            "n'est ni controle ni enregistre dans les artefacts anterieurs : il est "
            "affiche par palier, et la comparaison porte sur des experiences qui "
            "peuvent differer sur ce point -- c'est au lecteur d'en tenir compte",
            "appariement": "refus si les ensembles d'items different",
            "palier_absent": "un rung sans artefact mesure sort dans non_atteints "
            "avec sa raison, jamais un zero",
            "taille_d_un_palier": "lue au modele servi (trace.served_models), jamais au nom "
            "du fichier ; un modele demande absent de la liste servie est refuse",
            "provenance_non_etablie": "un artefact sans trace.served_models porte "
            "provenance='non etablie' : sa taille se lit alors au modele demande, et le "
            "rapport le dit",
            "above_chance": "le franchissement du p95 d'une bande de 200 tirages est un "
            "seuil, pas une probabilite ; la queue exacte du kappa sous le nul par "
            "permutation est publiee par palier (banc_exact)",
        },
    }
    rapport["couverture"] = couverture(rapport)
    rapport["non_atteints"] = [
        {"taille_b": ligne["taille_b"], "raison": ligne["raison"]}
        for ligne in rapport["couverture"]
        if ligne["etat"] == "non atteint"
    ]
    rapport["provenances"] = {
        pal["etiquette"]: {
            "provenance": pal["provenance"],
            "served_model": pal["served_model"],
        }
        for pal in lignes
        if pal["provenance"] != "servie" or pal["served_model"] is None
    }
    return rapport


def _fmt(valeur: Any, digits: int = 3) -> str:
    if valeur is None:
        return "—"
    if isinstance(valeur, float):
        return f"{valeur:.{digits}f}"
    return str(valeur)


def _fmt_p(valeur: float | None) -> str:
    """Une probabilite, en notation scientifique quand elle est petite.

    ``0.0000`` se lirait comme un zero mesure alors qu'une queue exacte n'est
    jamais nulle : la valeur petite se rend en puissance de dix.
    """
    if valeur is None:
        return "—"
    if valeur < 1e-3:
        return f"{valeur:.2e}"
    return f"{valeur:.4f}"


def _fmt_affectations(exact: Mapping[str, Any]) -> str:
    """Les affectations enumerees : ``n!`` quand le total en est une."""
    total, n = exact.get("n_affectations"), exact.get("n")
    if isinstance(total, int) and isinstance(n, int) and total == math.factorial(n):
        return f"{n}! = {total}"
    return str(total)


def _taille_b(modele: Any) -> float | None:
    """La taille portee par un identifiant de modele, en milliards (``None`` sinon)."""
    if not isinstance(modele, str):
        return None
    trouve = _SIZE_TOKEN.search(modele)
    return float(trouve.group(1)) if trouve else None


def couverture(rapport: Mapping[str, Any]) -> list[dict]:
    """Les rungs de l'echelle et l'artefact qui les couvre, s'il existe.

    La correspondance se fait sur le **modele servi** : un fichier dont
    l'etiquette nomme un rung absent ne couvre ce rung que si sa trace sert un
    modele de cette taille. Un rung sans artefact sort ``non atteint`` avec sa
    raison, jamais un zero -- meme regle que pour un palier absent.

    Quand une trace ne nomme pas ses modeles servis, la provenance n'est pas
    etablie : la taille est alors lue au modele **demande**, et la ligne le
    declare au lieu de l'appeler « mesure » sans nuance (#31142).
    """
    mesurees: dict[float, tuple[str, str]] = {}
    for pal in rapport.get("paliers") or []:
        nom = pal.get("served_model") or pal.get("model")
        provenance = "servie" if pal.get("served_model") else "non etablie"
        taille = _taille_b(nom)
        if taille is not None and taille not in mesurees:
            mesurees[taille] = (f"{nom} (`{pal.get('etiquette')}`)", provenance)
    lignes = []
    for rung in LADDER_B:
        modele, provenance = mesurees.get(rung, (None, "non etablie"))
        lignes.append(
            {
                "taille_b": rung,
                "modele": modele,
                "provenance": provenance if modele else None,
                "etat": "mesure" if modele else "non atteint",
                "raison": (
                    None
                    if modele
                    else "aucun artefact ne sert un modele de cette taille sur l'echelle"
                ),
            }
        )
    hors_echelle = sorted(t for t in mesurees if t not in LADDER_B)
    for taille in hors_echelle:
        modele, provenance = mesurees[taille]
        lignes.append(
            {
                "taille_b": taille,
                "modele": modele,
                "provenance": provenance,
                "etat": "hors echelle",
                "raison": "servi par un artefact, mais absent de l'echelle #20299",
            }
        )
    return lignes


def _sources_par_corpus(artifact: Mapping[str, Any]) -> dict:
    """Les mesures par source de corpus, lues dans les mesures de la chaine.

    Chaque source porte son ``kappa``, son effectif et **la liste de ses
    items** : c'est cette liste qui permet de dire si deux runs ont mesure
    la meme population pour cette source.
    """
    mesures = artifact.get("measures") or {}
    par_source = (
        (mesures.get("vs_reference_by_source") or {}).get("par_source_de_corpus") or {}
    )
    return {
        source: {
            "kappa": valeur.get("kappa"),
            "n": valeur.get("n"),
            "items": list(valeur.get("items") or []),
        }
        for source, valeur in par_source.items()
        if isinstance(valeur, dict)
    }


def _kappa_controle(artifact: Mapping[str, Any]) -> float | None:
    """L'accord du bras de controle (rubric inverse) avec la reference."""
    mesures = artifact.get("measures") or {}
    entree = _entry(mesures.get("vs_reference_banc"), CONTROL_SUFFIX)
    return (entree or {}).get("kappa")


def _lecture_propre(palier_lu: Mapping[str, Any]) -> tuple[str, str]:
    """La lecture que porte un palier, sans comparaison a un autre palier.

    Meme regle que la lecture de l'echelle, mais ramenee au palier lui-meme :
    il est degenere (il ne discrimine plus), son profil s'inverse sur la
    taxonomie (``rho <= 0``) ou son accord avec la reference est negatif --
    le phenomene a change de nature ; sinon il n'a change que d'amplitude.
    """
    if palier_lu["degenerate"]:
        return "NATURE", (
            f"le modele ne discrimine plus : {palier_lu['modal_label_share']:.0%} "
            "des predictions portent un seul label"
        )
    rho = palier_lu.get("rho_profil")
    if rho is not None and rho <= 0:
        return "NATURE", (
            f"le profil du modele s'inverse sur la taxonomie (rho={rho:.2f})"
        )
    kappa = palier_lu.get("kappa_vs_reference")
    if kappa is not None and kappa < 0:
        return "NATURE", "l'accord avec la reference est negatif"
    return "AMPLITUDE", "le profil se conserve et l'accord avec la reference reste positif"


def variabilite(run_a: Mapping[str, Any], run_b: Mapping[str, Any]) -> dict:
    """La variation mesuree entre deux runs de meme protocole.

    #20299 demande une lecture de l'echelle qui soit **rejouable** : meme
    graine, meme prompt, meme temperature. Cette fonction mesure ce que deux
    runs reellement produits de la meme campagne, et refuse de comparer ce
    qui n'est pas comparable (modele different, population differente,
    protocole different sur un champ autre que la graine).

    Elle rend, pour deux runs :

    * l'ecart de **distribution predite** (par label, distance de variation
      totale, nombre d'items deplaces) ;
    * l'ecart d'**accord avec la reference** (kappa) et de **profil** (rho) ;
    * la **lecture** que porte chaque run, et sa stabilite ;
    * l'ecart d'**accord par source de corpus**, avec pour chaque source le
      fait qu'elle est ou non **controlee** (les deux runs y ont mesure les
      memes items).

    Ce dernier point est le coeur de la mesure : la graine de la chaine
    pilote aussi le **tirage** de la population heuristique (Argumentum), donc
    deux runs de meme protocole peuvent ne pas avoir mesure les memes
    instances. Un ecart sur une source dont les items differe ne dit rien de
    la reproductibilite : il melange l'echantillon et le run. Un ecart sur une
    source dont les items sont **identiques** la mesure : c'est la
    reproductibilite proprement dite. La fonction ne confond pas les deux.

    Le regime de la mesure est explicite : a temperature 0 la generation est
    gloutonne, la graine ne pilote donc pas la sortie, et un ecart mesure sur
    une population identique serait celui du **service** (composition des
    lots, ordre des reductions) plutot que celui d'un tirage. A temperature
    positive, l'ecart mesure est celui du tirage.
    """
    a, b = palier(run_a), palier(run_b)
    if a["model"] != b["model"]:
        raise StabilityMismatch(
            f"modeles differents : {a['model']!r} et {b['model']!r}"
        )
    if (a["n_items"], a["n_records"]) != (b["n_items"], b["n_records"]):
        raise StabilityMismatch(
            f"bras de population differents : {a['n_items']} items / "
            f"{a['n_records']} enregistrements contre {b['n_items']} items / "
            f"{b['n_records']} enregistrements"
        )
    for champ in CHAMPS_STABILITE:
        valeur_a = a["protocole"].get(champ)
        valeur_b = b["protocole"].get(champ)
        if valeur_a != valeur_b:
            raise StabilityMismatch(
                f"protocole different sur {champ!r} : {valeur_a!r} et {valeur_b!r}"
            )

    temperature = a["protocole"].get("temperature") or 0.0
    if temperature > 0:
        regime = (
            "tirage (temperature > 0) : l'ecart mesure est induit par la graine"
        )
    else:
        regime = (
            "tirage nul (temperature 0) : la generation est gloutonne, la graine "
            "ne pilote pas la sortie ; l'ecart mesure est celui du service "
            "(composition des lots, ordre des reductions), pas celui d'un tirage"
        )

    pred_a = dict(a["predicted_distribution"] or {})
    pred_b = dict(b["predicted_distribution"] or {})
    labels = sorted(set(pred_a) | set(pred_b))
    total_a = sum(pred_a.values())
    total_b = sum(pred_b.values())
    ecarts = {label: pred_b.get(label, 0) - pred_a.get(label, 0) for label in labels}
    distance = 0.0
    if total_a and total_b:
        distance = 0.5 * sum(
            abs(pred_a.get(label, 0) / total_a - pred_b.get(label, 0) / total_b)
            for label in labels
        )
    # Un item deplace compte pour 1 : la variation totale des effectifs
    # compte deux fois le deplacement (un item quitte un label pour un autre).
    items_deplaces = 0.5 * sum(abs(valeur) for valeur in ecarts.values())

    lecture_a, motif_a = _lecture_propre(a)
    lecture_b, motif_b = _lecture_propre(b)

    sources_a = _sources_par_corpus(run_a)
    sources_b = _sources_par_corpus(run_b)
    par_source = {}
    for source in sorted(set(sources_a) | set(sources_b)):
        entree_a = sources_a.get(source) or {}
        entree_b = sources_b.get(source) or {}
        items_a = set(entree_a.get("items") or [])
        items_b = set(entree_b.get("items") or [])
        kappa_a = entree_a.get("kappa")
        kappa_b = entree_b.get("kappa")
        ecart = (
            kappa_b - kappa_a
            if kappa_a is not None and kappa_b is not None
            else None
        )
        par_source[source] = {
            "n": entree_a.get("n"),
            "items_identiques": items_a == items_b,
            "controle": items_a == items_b,
            "items_communs": len(items_a & items_b),
            "items_exclusifs_run_a": sorted(items_a - items_b),
            "items_exclusifs_run_b": sorted(items_b - items_a),
            "run_a": kappa_a,
            "run_b": kappa_b,
            "ecart": ecart,
            "kappa_identique": (
                kappa_a == kappa_b
                if kappa_a is not None and kappa_b is not None
                else None
            ),
        }

    items_a = set(a["items"])
    items_b = set(b["items"])
    population = {
        "identique": items_a == items_b,
        "n_items_mesures": len(items_a),
        "items_communs": len(items_a & items_b),
        "items_exclusifs_run_a": sorted(items_a - items_b),
        "items_exclusifs_run_b": sorted(items_b - items_a),
    }

    controlees = {
        source: valeurs
        for source, valeurs in par_source.items()
        if valeurs["controle"]
    }
    non_controlees = {
        source: valeurs
        for source, valeurs in par_source.items()
        if not valeurs["controle"]
    }
    ecarts_controles = [
        abs(valeurs["ecart"])
        for valeurs in controlees.values()
        if valeurs["ecart"] is not None
    ]
    reproductibilite = {
        "sources_controlees": sorted(controlees),
        "sources_non_controlees": sorted(non_controlees),
        "kappa_identique_sur_les_sources_controlees": (
            all(valeurs["kappa_identique"] for valeurs in controlees.values())
            if controlees
            else None
        ),
        "ecart_max_sur_les_sources_controlees": (
            max(ecarts_controles) if ecarts_controles else None
        ),
        "lecture": (
            "les deux runs reproduisent exactement l'accord sur les sources dont "
            "les items sont identiques : l'ecart mesure vient de l'echantillon, "
            "pas du run"
            if non_controlees and controlees
            and all(valeurs["kappa_identique"] for valeurs in controlees.values())
            else "l'accord differe sur une source dont les items sont identiques : "
            "l'ecart porte sur le run lui-meme"
        ),
    }

    rapport = {
        "modele": a["model"],
        "regime": regime,
        "graine": {
            "run_a": a["protocole"].get("seed"),
            "run_b": b["protocole"].get("seed"),
        },
        "protocole": {champ: a["protocole"].get(champ) for champ in PROTOCOL_FIELDS},
        "population": {
            "n_items": a["n_items"],
            "n_records": a["n_records"],
            "n_items_mesures": len(a["items"]),
            **population,
        },
        "distribution_predite": {
            "run_a": pred_a,
            "run_b": pred_b,
            "ecart_par_label": ecarts,
            "distance_variation_totale": distance,
            "items_deplaces": items_deplaces,
            "part_label_modal": {
                "run_a": a["modal_label_share"],
                "run_b": b["modal_label_share"],
            },
        },
        "accord_reference": {
            "run_a": a["kappa_vs_reference"],
            "run_b": b["kappa_vs_reference"],
            "ecart": (
                b["kappa_vs_reference"] - a["kappa_vs_reference"]
                if a["kappa_vs_reference"] is not None
                and b["kappa_vs_reference"] is not None
                else None
            ),
            "controle": {
                "run_a": _kappa_controle(run_a),
                "run_b": _kappa_controle(run_b),
            },
        },
        "profil": {
            "run_a": a["rho_profil"],
            "run_b": b["rho_profil"],
            "ecart": (
                b["rho_profil"] - a["rho_profil"]
                if a["rho_profil"] is not None and b["rho_profil"] is not None
                else None
            ),
        },
        "auto_accord_banc": {
            "run_a": a["kappa_self_banc"],
            "run_b": b["kappa_self_banc"],
            "au_dessus_du_chance": {
                "run_a": a["above_chance_banc"],
                "run_b": b["above_chance_banc"],
            },
        },
        "lecture": {
            "run_a": lecture_a,
            "run_b": lecture_b,
            "motif_run_a": motif_a,
            "motif_run_b": motif_b,
            "stable": lecture_a == lecture_b,
        },
        "par_source_de_corpus": par_source,
        "reproductibilite": reproductibilite,
        "couts": {
            "tokens_par_item": {
                "run_a": a["tokens_par_item"],
                "run_b": b["tokens_par_item"],
            }
        },
        "regles": {
            "comparabilite": "refus si le modele servi, la taille de la "
            "population ou un champ de protocole autre que la graine differe",
            "decomposition": "une source dont les items different entre les "
            "deux runs n'est pas une mesure de reproductibilite : l'ecart y "
            "mélange l'echantillon et le run",
            "regime": "explicite : a temperature 0 la generation est gloutonne, "
            "la graine ne pilote pas la sortie ; un ecart sur une population "
            "identique serait celui du service",
            "lecture": "la lecture propre au palier, comparee entre les deux runs",
            "aucune_aggregation": "aucune agregation entre runs : chaque ecart "
            "est designe et compte",
        },
    }
    return rapport


def markdown_variabilite(rapport: Mapping[str, Any]) -> str:
    """Rend le rapport de stabilite en markdown."""
    lignes = ["# Chaine humour ICT-35 : stabilite entre deux runs (#20299)", ""]
    lignes.append(f"- modele servi : **{rapport['modele']}**")
    lignes.append(f"- regime : {rapport['regime']}")
    lignes.append(
        f"- graines : {rapport['graine']['run_a']} (run A) et "
        f"{rapport['graine']['run_b']} (run B) ; protocole identique par ailleurs"
    )
    lignes.append(
        f"- population : {rapport['population']['n_items_mesures']} items mesures, "
        f"{rapport['population']['n_items']} items / "
        f"{rapport['population']['n_records']} enregistrements dans l'artefact"
    )
    lignes.append(
        "- **population identique entre les deux runs** : "
        + ("oui" if rapport["population"]["identique"] else "**non**")
        + f" ({rapport['population']['items_communs']} items communs sur "
        f"{rapport['population']['n_items_mesures']})"
    )
    lignes.append("")
    lignes.append("## Grandeurs comparees")
    lignes.append("")
    lignes.append("| grandeur | run A | run B | ecart |")
    lignes.append("|---|---|---|---|")
    dist = rapport["distribution_predite"]
    lignes.append(
        "| part du label modal | {a} | {b} | — |".format(
            a=_fmt(dist["part_label_modal"]["run_a"], 3),
            b=_fmt(dist["part_label_modal"]["run_b"], 3),
        )
    )
    lignes.append(
        "| kappa vs reference | {a} | {b} | {e} |".format(
            a=_fmt(rapport["accord_reference"]["run_a"]),
            b=_fmt(rapport["accord_reference"]["run_b"]),
            e=_fmt(rapport["accord_reference"]["ecart"]),
        )
    )
    lignes.append(
        "| kappa controle (population complete, non controle) | {a} | {b} | — |".format(
            a=_fmt(rapport["accord_reference"]["controle"]["run_a"]),
            b=_fmt(rapport["accord_reference"]["controle"]["run_b"]),
        )
    )
    lignes.append(
        "| rho profil | {a} | {b} | {e} |".format(
            a=_fmt(rapport["profil"]["run_a"], 2),
            b=_fmt(rapport["profil"]["run_b"], 2),
            e=_fmt(rapport["profil"]["ecart"], 3),
        )
    )
    lignes.append(
        "| auto-accord banc | {a} | {b} | — |".format(
            a=_fmt(rapport["auto_accord_banc"]["run_a"]),
            b=_fmt(rapport["auto_accord_banc"]["run_b"]),
        )
    )
    lignes.append(
        "| tokens par item | {a} | {b} | — |".format(
            a=_fmt(rapport["couts"]["tokens_par_item"]["run_a"], 0),
            b=_fmt(rapport["couts"]["tokens_par_item"]["run_b"], 0),
        )
    )
    lignes.append(
        "| lecture du palier | **{a}** | **{b}** | {s} |".format(
            a=rapport["lecture"]["run_a"],
            b=rapport["lecture"]["run_b"],
            s="**stable**" if rapport["lecture"]["stable"] else "**instable**",
        )
    )
    lignes.append("")
    lignes.append("## Distribution predite")
    lignes.append("")
    lignes.append("| label | run A | run B | ecart |")
    lignes.append("|---|---|---|---|")
    for label in sorted(set(dist["run_a"]) | set(dist["run_b"])):
        lignes.append(
            "| {label} | {a} | {b} | {e:+d} |".format(
                label=label,
                a=dist["run_a"].get(label, 0),
                b=dist["run_b"].get(label, 0),
                e=dist["ecart_par_label"].get(label, 0),
            )
        )
    lignes.append("")
    lignes.append(
        f"- items deplaces : **{dist['items_deplaces']:g}** ; distance de variation "
        f"totale : **{dist['distance_variation_totale']:.3f}**"
    )
    lignes.append("")
    lignes.append("## Accord par source de corpus")
    lignes.append("")
    lignes.append(
        "Une source **controlee** est une source dont les deux runs ont mesure "
        "les memes items : l'ecart de kappa y mesure la reproductibilite du "
        "run. Une source **non controlee** a tire des items differents : l'ecart "
        "y melange l'echantillon et le run, il ne dit rien de la "
        "reproductibilite."
    )
    lignes.append("")
    lignes.append("| source | n | items identiques | controle | run A | run B | ecart |")
    lignes.append("|---|---|---|---|---|---|---|")
    for source, valeurs in rapport["par_source_de_corpus"].items():
        lignes.append(
            "| {source} | {n} | {i} | {c} | {a} | {b} | {e} |".format(
                source=source,
                n=valeurs["n"],
                i="oui" if valeurs["items_identiques"] else "**non**",
                c="oui" if valeurs["controle"] else "**non**",
                a=_fmt(valeurs["run_a"]),
                b=_fmt(valeurs["run_b"]),
                e=_fmt(valeurs["ecart"]),
            )
        )
    lignes.append("")
    repro = rapport["reproductibilite"]
    lignes.append("## Reproductibilite")
    lignes.append("")
    lignes.append(
        f"- sources controlees : {', '.join(repro['sources_controlees']) or '—'}"
    )
    lignes.append(
        f"- sources non controlees : {', '.join(repro['sources_non_controlees']) or '—'}"
    )
    lignes.append(
        "- kappa identique sur toutes les sources controlees : "
        + (
            "**oui**"
            if repro["kappa_identique_sur_les_sources_controlees"]
            else "**non**"
        )
    )
    lignes.append(
        f"- ecart maximal sur les sources controlees : "
        f"{_fmt(repro['ecart_max_sur_les_sources_controlees'])}"
    )
    lignes.append(f"- lecture : {repro['lecture']}")
    lignes.append("")
    return "\n".join(lignes) + "\n"


def _resume_serving(palier: Mapping[str, Any]) -> str:
    """Resume lisible du regime de chargement d'un palier.

    Un artefact anterieur a l'echelle ne porte pas ce regime : le resume
    dit alors "non enregistre" plutot que de laisser croire a une egalite.
    """
    regime = palier.get("serving") or {}
    morceaux = [
        f"{champ}={regime[champ]}"
        for champ in SERVING_FIELDS
        if regime.get(champ)
    ]
    return " / ".join(morceaux) if morceaux else "non enregistre"


def markdown(rapport: Mapping[str, Any]) -> str:
    """Rend le rapport en markdown (tableau par palier, sans agregation)."""
    lignes = ["# Chaine humour ICT-35 : comparaison inter-tailles (#20299)", ""]
    lignes.append(f"- palier de tete : **{rapport['tete_model']}** (`{rapport['tete']}`)")
    lignes.append("- protocole identique a chaque palier : meme graine, meme version de prompt, "
                  "meme temperature, meme `top_p`, meme budget de tokens, meme ensemble d'items")
    lignes.append("- aucune moyenne entre paliers : chaque ligne est un palier")
    lignes.append(
        "- **regime de chargement : hors protocole controle** -- le protocole compare "
        "graine, prompt, temperature, `top_p`, budget et ensemble d'items ; le "
        "regime (moteur, dtype, quantification, device) n'est ni refuse ni enregistre "
        "dans les artefacts anterieurs : il est affiche par palier dans la section "
        "'Regime de chargement', et deux paliers peuvent differer sur ce point sans "
        "que la comparaison le signale"
    )
    lignes.append(
        "- **une seule graine par palier** dans le tableau (graine "
        f"{rapport['paliers'][0]['protocole'].get('seed')}) : la variante de graine "
        "mesuree sur le palier 0.8B est en fin de document, et l'ecart mesure "
        "entre deux runs du meme palier est quantifie dans "
        "`humor_llm_chain_stabilite_20299.md` -- un nombre de ce tableau se lit "
        "avec la largeur que ce rapport etablit"
    )
    lignes.append("")
    lignes.append("| palier | modele | kappa vs reference (n) | auto-accord banc (n) | "
                  "au-dessus du hasard | rho profil | part label modal | tokens/item | lecture |")
    lignes.append("|---|---|---|---|---|---|---|---|---|")
    for pal in rapport["paliers"]:
        lignes.append(
            "| {etiquette} | {modele} | {kappa} ({n}) | {selfk} ({nself}) | {chance} | {rho} | "
            "{modal} | {tokens} | **{lecture}** |".format(
                etiquette=pal["etiquette"],
                modele=_fmt(pal.get("model")),
                kappa=_fmt(pal.get("kappa_vs_reference")),
                n=pal.get("n_vs_reference"),
                selfk=_fmt(pal.get("kappa_self_banc")),
                nself=pal.get("n_self_banc"),
                chance=_fmt(pal.get("above_chance_banc")),
                rho=_fmt(pal.get("rho_profil"), 2),
                modal=(
                    f"{pal['modal_label_share']:.0%}"
                    if pal.get("modal_label_share") is not None else "—"
                ),
                tokens=_fmt(pal.get("tokens_par_item"), 0),
                lecture=pal.get("lecture", "—"),
            )
        )
    lignes.append("")
    for pal in rapport["paliers"]:
        lignes.append(f"## {pal['etiquette']} — `{pal.get('model')}`")
        lignes.append(f"- items : {pal.get('n_items')} · enregistrements : {pal.get('n_records')}")
        lignes.append(f"- lecture : **{pal.get('lecture')}** — {pal.get('motif')}")
        if pal.get("delta_kappa_vs_tete") is not None:
            lignes.append(f"- ecart d'accord avec la tete : {pal['delta_kappa_vs_tete']:+.3f}")
        lignes.append(f"- bande du hasard (auto-accord banc) : p95 = {_fmt(pal.get('chance_p95_banc'))}")
        lignes.append(
            f"- modele servi : `{pal.get('served_model') or '—'}`"
            f" (provenance **{pal.get('provenance')}**"
            + ("" if pal.get("served_model") else " -- liste servie absente, la taille se lit au modele demande")
            + ")"
        )
        lignes.append(
            f"- regime de chargement : {_resume_serving(pal)}"
            + ("" if pal.get("serving_connu") else " (la trace de cet artefact ne le porte pas)")
        )
        exact = pal.get("banc_exact") or {}
        if exact.get("p_exact") is not None:
            lignes.append(
                f"- queue exacte du kappa (banc) : p = {_fmt_p(exact['p_exact'])} "
                f"(diagonale {exact['diagonale_observee']}/{exact['n']} ; "
                f"{_fmt_affectations(exact)} affectations enumerees, sans tirage)"
            )
        else:
            lignes.append("- queue exacte du kappa (banc) : — (matrice de confusion absente)")
        lignes.append("")
    lignes.append("## Regime de chargement")
    lignes.append("")
    lignes.append(
        "Ce que le service a fait du modele n'est ni refuse par l'organe ni "
        "enregistre dans les artefacts anterieurs : la comparaison porte donc sur "
        "des experiences qui peuvent differer sur ce point. Un palier sans "
        "regime enregistre le dit ; deux paliers de regime different ne sont pas "
        "pour autant des experiences identiques."
    )
    lignes.append("")
    lignes.append("| palier | modele | regime de chargement |")
    lignes.append("|---|---|---|")
    for pal in rapport["paliers"]:
        lignes.append(
            f"| {pal['etiquette']} | `{pal.get('model')}` | {_resume_serving(pal)} |"
        )
    lignes.append("")
    lignes.append("## Couverture de l'echelle (#20299)")
    lignes.append("")
    lignes.append(
        "La taille d'un palier se lit au **modele servi** (`trace.served_models`), jamais au nom "
        "de son fichier : une etiquette peut nommer un rung que la campagne n'a pas mesure. "
        "Un modele demande absent de la liste servie fait refuser la comparaison ; une trace "
        "sans liste servie porte une provenance `non etablie`. Un rung sans artefact est "
        "`non atteint` avec sa raison, jamais un zero."
    )
    lignes.append("")
    lignes.append("| taille | modele mesure | provenance | etat |")
    lignes.append("|---|---|---|---|")
    for ligne in couverture(rapport):
        lignes.append(
            "| {taille} | {modele} | {provenance} | **{etat}** |".format(
                taille=f"{ligne['taille_b']:g}B",
                modele=ligne["modele"] or "—",
                provenance=ligne["provenance"] or "—",
                etat=ligne["etat"],
            )
        )
    lignes.append("")
    return "\n".join(lignes) + "\n"


def porte_la_sentinelle(contenu: str) -> bool:
    """Le contenu porte-t-il la sentinelle de rapport **tenu a la main** ?"""
    return SENTINELLE_TENU_A_LA_MAIN in contenu


def lignes_disparues(ancien: str, nouveau: str) -> int:
    """Nombre de lignes de l'ancien contenu que le nouveau ne contient plus.

    C'est la mesure de ce qu'une regeneration **effacerait** : le diff unifie
    compte les lignes retirees (presentes avant, absentes apres).
    """
    diff = difflib.unified_diff(
        ancien.splitlines(), nouveau.splitlines(), lineterm=""
    )
    return sum(
        1 for ligne in diff if ligne.startswith("-") and not ligne.startswith("---")
    )


def ecrire_markdown(chemin: str | Path, texte: str) -> int:
    """Ecrit le rapport, ou refuse d'ecraser un rapport tenu a la main (#35334).

    Renvoie 0 quand le fichier est ecrit, ``CODE_REFUS_ECRASEMENT`` quand la
    sentinelle est presente : dans ce cas **rien n'est ecrit**, et le refus
    nomme le chemin et le nombre de lignes qui auraient disparu. La lecture
    se fait en UTF-8 et l'ecriture en LF, comme les fichiers commites.
    """
    cible = Path(chemin)
    if cible.is_file():
        ancien = cible.read_text(encoding="utf-8")
        if porte_la_sentinelle(ancien):
            perdues = lignes_disparues(ancien, texte)
            print(
                f"REFUS : {cible} est tenu a la main (sentinelle "
                f"{SENTINELLE_TENU_A_LA_MAIN}) ; {perdues} ligne(s) "
                "auraient disparu. Rien n'a ete ecrit.",
                file=sys.stderr,
            )
            return CODE_REFUS_ECRASEMENT
    with cible.open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(texte)
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "artefacts", nargs="*", help="artefacts de chaine, tete en dernier"
    )
    parser.add_argument(
        "--stabilite",
        nargs=2,
        metavar=("RUN_A", "RUN_B"),
        help="mesure l'ecart entre deux runs de meme protocole (meme modele, "
        "meme population) au lieu de comparer des paliers",
    )
    parser.add_argument("--markdown", action="store_true")
    parser.add_argument(
        "--markdown-fichier",
        metavar="CHEMIN",
        help="ecrit le markdown dans CHEMIN au lieu de stdout ; refuse "
        "d'ecraser un rapport tenu a la main (#35334)",
    )
    parser.add_argument("--json", dest="as_json", action="store_true")
    args = parser.parse_args(argv)

    if args.stabilite:
        return _main_stabilite(args)

    artifacts = []
    for chemin in args.artefacts:
        path = Path(chemin)
        if not path.is_file():
            print(f"palier non atteint : {chemin} (artefact absent)", file=sys.stderr)
            continue
        artifacts.append((path.stem, _load(path)))
    if not artifacts:
        print("aucun artefact lisible", file=sys.stderr)
        return 1

    try:
        rapport = comparer(artifacts)
    except (ProtocolMismatch, PopulationMismatch, ProvenanceMismatch) as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2

    if args.markdown_fichier:
        if args.as_json:
            print(
                "REFUS : --markdown-fichier et --json sont exclusifs",
                file=sys.stderr,
            )
            return 2
        return ecrire_markdown(args.markdown_fichier, markdown(rapport))

    if args.as_json:
        print(json.dumps(rapport, ensure_ascii=False, indent=1))
    else:
        print(markdown(rapport) if args.markdown else json.dumps(rapport, ensure_ascii=False, indent=1))
    return 0


def _main_stabilite(args: argparse.Namespace) -> int:
    """Le mode stabilite : deux runs de meme protocole, un ecart mesure."""
    runs = []
    for chemin in args.stabilite:
        path = Path(chemin)
        if not path.is_file():
            print(f"run absent : {chemin}", file=sys.stderr)
            return 1
        runs.append(_load(path))
    try:
        rapport = variabilite(runs[0], runs[1])
    except StabilityMismatch as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2
    if args.markdown_fichier:
        if args.as_json:
            print(
                "REFUS : --markdown-fichier et --json sont exclusifs",
                file=sys.stderr,
            )
            return 2
        return ecrire_markdown(args.markdown_fichier, markdown_variabilite(rapport))
    if args.as_json:
        print(json.dumps(rapport, ensure_ascii=False, indent=1))
    else:
        print(
            markdown_variabilite(rapport)
            if args.markdown
            else json.dumps(rapport, ensure_ascii=False, indent=1)
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
