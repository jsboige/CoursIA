"""Rendu Markdown du rapport de mesure nb-coder."""
from __future__ import annotations

from nb_coder_traces import NON_MESURE

CAUSES = ("compile", "structure", "prose", "navigation", "organe de garde", "autre")


def formater(rapport: dict) -> str:
    """Tableau markdown : les six colonnes, avec les valeurs non mesurées."""
    colonnes = rapport["colonnes"]
    fenetre = rapport["fenetre"]
    lignes = [
        f"# Table de mesure du pilote nb-coder — {fenetre['depuis']} → {fenetre['jusqu_a']}",
        "",
        f"Repo : `{fenetre['repo']}` · lanes : {', '.join(rapport['lanes'])} · "
        f"population : **{rapport['population']} PR(s)**"
        + (" · **fenêtre tronquée** (`tronquee: true`)" if rapport["tronquee"] else ""),
        "",
        "| # | Colonne | Valeur | Provenance |",
        "|---|---|---|---|",
    ]
    c1 = colonnes["1_prs"]
    lignes.append(
        f"| 1 | PRs ouvertes / fermées sans merge / mergées | "
        f"{c1['ouvertes']} / {c1['fermees_sans_merge']} / {c1['mergees']} | `{c1['provenance']}` |"
    )
    c2 = colonnes["2_demandes"]
    lignes.append(
        f"| 2 | Mergées sans / avec demande de changements | "
        f"{c2['mergees_sans_demande']} / {c2['mergees_avec_demande']} | `{c2['provenance']}` |"
    )
    c3 = colonnes["3_causes"]
    detail_causes = ", ".join(f"{cause}={c3['comptes'].get(cause, 0)}" for cause in CAUSES)
    lignes.append(f"| 3 | Demandes de changements par cause | {detail_causes} | `{c3['provenance']}` |")
    c4 = colonnes["4_durees"]
    ouv = c4["ouverture_merge_h"]
    pap = c4["papermill_duration_s"]

    def _fragment(stats: dict, cle: str, unite: str) -> str:
        """Fragment « , moyenne 12 h » — vide quand la valeur n'est pas mesuree.

        Construit par concatenation, JAMAIS par une f-string imbriquee : les
        f-strings imbriquees sont interdites avant Python 3.12 (PEP 701), et
        la CI de ce repo interprete en 3.11 — une f-string imbriquee y est
        une SyntaxError de parsing, pas un simple avertissement.
        """
        valeur = stats.get(cle)
        if valeur is None:
            return ""
        return ", " + cle + " " + str(valeur) + " " + unite

    detail_ouverture = "".join(_fragment(ouv, cle, "h") for cle in ("moyenne", "min", "max"))
    detail_papermill = _fragment(pap, "moyenne", "s") or ", " + NON_MESURE
    lignes.append(
        f"| 4 | Durée par carnet | ouverture→merge : n={ouv['n']}"
        f"{detail_ouverture}"
        f" · papermill : n={pap['n']}"
        f"{detail_papermill} | "
        f"`{c4['provenance']}` |"
    )
    c5 = colonnes["5_tokens_par_modele"]
    modeles = c5["modeles"]
    detail_modeles = ", ".join(
        f"{modele} : PRs={m['prs']}, tokens={m['tokens'] if m['tokens'] is not None else NON_MESURE} "
        f"(par PR : {m.get('prs_tokens', {})}; traces {m.get('issues_traces', [])}; "
        f"provenance {m['tokens_source']})"
        for modele, m in sorted(modeles.items())
    ) or f"aucun `model_used` lu · {NON_MESURE}"
    lignes.append(f"| 5 | Tokens par modèle | {detail_modeles} | `{c5['provenance']}` |")
    c6 = colonnes["6_refus_du_gate"]
    refus_modele = ", ".join(
        f"{modele} : refus={m['refus']}, mesures={m['mesures']}, "
        f"traces={','.join(map(str, m['prs']))}, provenance={m['trace']}"
        for modele, m in sorted(c6["par_modele"].items())
    )
    lignes.append(
        f"| 6 | Refus du gate | {c6['prs_avec_refus']} refus explicite(s) "
        f"sur {c6['prs_mesurees']} PR(s) mesurée(s), {c6['mesures']} traces"
        + (f" · {refus_modele}" if refus_modele else f" — `{NON_MESURE}`")
        + f" | `{c6['provenance']}` |"
    )
    lignes.append("")
    lignes.append("## Requêtes d'origine")
    for provenance in rapport["requetes"]:
        lignes.append(f"- `{provenance['requete']}` → total_count={provenance['total_count']}, "
                      f"lus={provenance['lus']}, pages={provenance.get('pages', 1)}"
                      + (" · **tronquée**" if provenance.get("tronquee") else ""))
    return "\n".join(lignes)



def synthese(lignes: list[dict], traces_provenance: str) -> dict:
    """Les six colonnes, chacune avec sa provenance."""
    ouvertes = [l for l in lignes if l["categorie"] == "ouverte"]
    fermees = [l for l in lignes if l["categorie"] == "fermee_sans_merge"]
    mergees = [l for l in lignes if l["categorie"] == "mergee"]

    # Une PR dont les revues n'ont pas été lues en entier **sort du dénominateur** :
    # elle n'est jamais classée « sans demande de changements » sur un préfixe.
    mergees_examines = [l for l in mergees if not l.get("revues_incompletes")]
    avec_demande = [l for l in mergees_examines if l["demandes_de_changements"]]
    sans_demande = [l for l in mergees_examines if not l["demandes_de_changements"]]
    inexaminables = [l["numero"] for l in mergees if l.get("revues_incompletes")]

    # Fail-closed, comme la colonne 2 : une PR dont les revues n'ont pas été
    # lues en entier **ne compte pas** ses causes — on ne peut pas affirmer
    # une cause sur une lecture incomplète. La colonne 3 ne peut pas être plus
    # affirmative que la colonne 2 sur la même PR.
    lignes_examinees = [l for l in lignes if not l.get("revues_incompletes")]
    causes = {cause: 0 for cause in CAUSES}
    for ligne in lignes_examinees:
        for demande in ligne["demandes_de_changements"]:
            causes[demande["cause"]] = causes.get(demande["cause"], 0) + 1

    durees = [l["duree_ouverture_merge_h"] for l in mergees if l["duree_ouverture_merge_h"] is not None]
    papermill = [l["papermill_duration_s"] for l in mergees if l["papermill_duration_s"] is not None]

    modeles: dict[str, dict] = {}
    for ligne in lignes:
        modele = ligne["model_used"]
        if not modele:
            continue
        trace = {
            "tokens": ligne["tokens"],
            "tokens_source": ligne["tokens_source"],
            "tokens_verification": ligne.get("tokens_verification"),
            "tokens_verification_source": ligne.get("tokens_verification_source", ""),
            "modeles_verification": ligne.get("modeles_verification", []),
            "refus": ligne["refus"],
            "refus_source": ligne["refus_source"],
            "refus_mesure": ligne["refus_mesure"],
        }
        entree = modeles.setdefault(modele, {
            "prs": 0, "tokens": None,
            "tokens_source": f"{NON_MESURE} ({traces_provenance})",
            "tokens_par_pr": {},
            "tokens_verification": None,
            "tokens_verification_source": f"{NON_MESURE} ({traces_provenance})",
            "modeles_verification": [],
            "refus": None,
            "refus_source": f"{NON_MESURE} ({traces_provenance})",
            "refus_mesure": 0,
            "issues_traces": [],
        })
        entree["prs"] += 1
        if trace.get("tokens_verification") is not None:
            entree["tokens_verification"] = ((entree["tokens_verification"] or 0)
                                             + trace["tokens_verification"])
            entree["tokens_verification_source"] = trace["tokens_verification_source"]
        for nom in trace.get("modeles_verification") or []:
            if nom not in entree["modeles_verification"]:
                entree["modeles_verification"].append(nom)
        if trace.get("tokens") is not None:
            entree["tokens_par_pr"][str(ligne["numero"])] = {
                "valeur": trace["tokens"], "provenance": trace["tokens_source"]}
            entree["tokens"] = (entree["tokens"] or 0) + trace["tokens"]
            entree["tokens_source"] = trace["tokens_source"]
        if trace.get("refus_mesure"):
            entree["issues_traces"].append(ligne["numero"])
            entree["refus_mesure"] += trace["refus_mesure"]
            if trace["refus"] is True:
                entree["refus"] = True
            elif entree["refus"] is None:
                entree["refus"] = False
            entree["refus_source"] = trace["refus_source"]
        elif ligne["numero"] not in entree["issues_traces"]:
            entree["issues_traces"].append(ligne["numero"])

    refus_non_mesures = [l["numero"] for l in lignes if l["refus"] is None]

    return {
        "1_prs": {
            "ouvertes": len(ouvertes), "fermees_sans_merge": len(fermees),
            "mergees": len(mergees), "total": len(lignes),
            "provenance": "GET /search/issues (corps de PR) + GET /repos/{repo}/pulls/{n}",
        },
        "2_demandes": {
            "mergees_sans_demande": len(sans_demande),
            "mergees_avec_demande": len(avec_demande),
            "mergees_examines": len(mergees_examines),
            "revues_incompletes": inexaminables,
            "provenance": "GET /repos/{repo}/pulls/{n}/reviews (state=CHANGES_REQUESTED)",
        },
        "3_causes": {
            "comptes": causes,
            "demandes": sum(causes.values()),
            "prs_avec_demande": sum(1 for l in lignes_examinees if l["demandes_de_changements"]),
            "prs_revues_incompletes": [l["numero"] for l in lignes if l["revues_incompletes"]],
            "liste_fermee": list(CAUSES),
            "provenance": "corps des revues CHANGES_REQUESTED ; une page pleine ne vaut pas lecture complète",
        },
        "4_durees": {
            "ouverture_merge_h": {
                "n": len(durees),
                "moyenne": round(sum(durees) / len(durees), 2) if durees else None,
                "max": max(durees) if durees else None,
                "min": min(durees) if durees else None,
            },
            "papermill_duration_s": {
                "n": len(papermill),
                "moyenne": round(sum(papermill) / len(papermill), 2) if papermill else None,
            },
            "provenance": "created_at / merged_at des PRs ; metadata.papermill.duration au commit de merge (git show)",
        },
        "5_tokens_par_modele": {
            "modeles": {
                modele: {k: v for k, v in m.items() if k not in ("tokens_par_pr", "issues_traces")}
                | {"prs_tokens": m["tokens_par_pr"], "issues_traces": m["issues_traces"]}
                for modele, m in sorted(modeles.items())
            },
            "mesures": sum(1 for m in modeles.values() if m["tokens"] is not None),
            "provenance": traces_provenance,
        },
        "6_refus_du_gate": {
            "prs_avec_refus": sum(m["refus"] is True for m in modeles.values()),
            "prs_mesurees": sum(len(m["issues_traces"]) for m in modeles.values()),
            "prs_non_mesurees": refus_non_mesures,
            "mesures": sum(m["refus_mesure"] for m in modeles.values()),
            "par_modele": {modele: {"refus": m["refus"], "trace": m["refus_source"],
                                     "mesures": m["refus_mesure"], "prs": m["issues_traces"]}
                           for modele, m in sorted(modeles.items())},
            "provenance": traces_provenance,
        },
    }
