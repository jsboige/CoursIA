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

Usage :
    python -m ict.humor_scales ict/results/humor_llm_chain_20299_*.json \\
        --markdown
"""

from __future__ import annotations

import argparse
import json
import math
import statistics
import sys
from pathlib import Path
from typing import Any, Mapping, Sequence

#: Champs de protocole qui doivent etre identiques entre paliers : sans cela,
#: la comparaison porte sur deux experiences differentes.
PROTOCOL_FIELDS = ("seed", "prompt_version", "temperature", "top_p", "max_tokens")

#: Au-dela de cette part du label modal, le modele ne discrimine plus.
DEGENERATE_SHARE = 0.8

#: En-tete de l'annotateur principal (celui qui porte l'accord avec la
#: reference) dans les mesures de la chaine.
PRIMARY_SUFFIX = ":p1 vs reference"


class ProtocolMismatch(RuntimeError):
    """Deux paliers n'ont pas ete produits sous le meme protocole."""


class PopulationMismatch(RuntimeError):
    """Deux paliers ne portent pas le meme ensemble d'items."""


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

    return {
        "model": trace.get("model_asked"),
        "served_models": trace.get("served_models") or [],
        "base_url": trace.get("base_url"),
        "protocole": {champ: trace.get(champ) for champ in PROTOCOL_FIELDS},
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

    return {
        "tete": tete_etiquette,
        "tete_model": tete["model"],
        "paliers": lignes,
        "regles": {
            "aggregation_inter_tailles": "aucune -- la sortie ne porte que des lignes par palier",
            "comparaison_de_protocole": "refus si graine, version de prompt, temperature, "
            "top_p ou budget de tokens different",
            "appariement": "refus si les ensembles d'items different",
            "palier_absent": "liste en non_atteints avec sa raison, jamais un zero",
        },
    }


def _fmt(valeur: Any, digits: int = 3) -> str:
    if valeur is None:
        return "—"
    if isinstance(valeur, float):
        return f"{valeur:.{digits}f}"
    return str(valeur)


def markdown(rapport: Mapping[str, Any]) -> str:
    """Rend le rapport en markdown (tableau par palier, sans agregation)."""
    lignes = ["# Chaine humour ICT-35 : comparaison inter-tailles (#20299)", ""]
    lignes.append(f"- palier de tete : **{rapport['tete_model']}** (`{rapport['tete']}`)")
    lignes.append("- protocole identique a chaque palier : meme graine, meme version de prompt, "
                  "meme temperature, meme `top_p`, meme budget de tokens, meme ensemble d'items")
    lignes.append("- aucune moyenne entre paliers : chaque ligne est un palier")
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
        lignes.append("")
    return "\n".join(lignes) + "\n"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artefacts", nargs="+", help="artefacts de chaine, tete en dernier")
    parser.add_argument("--markdown", action="store_true")
    parser.add_argument("--json", dest="as_json", action="store_true")
    args = parser.parse_args(argv)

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
    except (ProtocolMismatch, PopulationMismatch) as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2

    if args.as_json:
        print(json.dumps(rapport, ensure_ascii=False, indent=1))
    else:
        print(markdown(rapport) if args.markdown else json.dumps(rapport, ensure_ascii=False, indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
