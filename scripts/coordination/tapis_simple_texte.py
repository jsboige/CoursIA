"""Tapis -- la SORTIE TEXTE du tirage : le rapport de ``tirer`` rendu en lignes.

Extraite de ``tapis_simple.py`` pour tenir le plafond des scripts neufs
(#29540, T3-a : la cle du tirage devient l'echeance, et le tirage conservatif).
``tapis_simple`` re-exporte ``texte`` : les appelants (``main``, les tests) ne
changent pas.

Ce frere n'importe jamais ``tapis_simple``. La fonction lit le seul rapport que
rend ``tapis_simple.tirer`` -- etat, ordre, historique, couverture,
monoculture, journal du tampon, grains, conteneurs -- sans lecture ni horloge :
au meme rapport correspond le meme texte.
"""
try:
    import tapis_couverture
except ImportError:  # importe en paquet : coordination.tapis_simple_texte
    from coordination import tapis_couverture

try:
    # Les files d'actions par role (D.5, #29540 T4-a) : rendu par le frere pur,
    # sur le bloc ``files_actions`` que ``tapis_simple.main`` a pose (T4-b).
    import tapis_files
except ImportError:  # importe en paquet : coordination.tapis_simple_texte
    from coordination import tapis_files


def texte(r: dict) -> str:
    """Le tirage en lignes : etat, ordre, historique, couverture, monoculture,
    journal du tampon, puis les grains et les conteneurs (marques)."""
    c = r["couverture"]
    h = c["historique"]
    pl = c["plus_longue_attente"] or {}
    mono = c["monoculture"]
    hist = ("complet" if h["complet"] else
            f"INCOMPLET (remontee jusqu'au {str(h['jusqu_a'] or 'debut')[:10]}, "
            f"{h['non_exactes']} issues a l'attente surestimee)")
    if h["erreur"]:
        hist += f", panne : {h['erreur'][:120]}"
    top = ", ".join(f"#{t['numero']} {t['fusions']} ({round(100 * t['part'])} %)"
                    for t in mono["top"]) or "aucune"
    lignes = [(f"Tapis simple, {r['maintenant']} : {r['ouvertes']} issues ouvertes, "
               f"{r['urne']} dans l'urne, {r['pause']} en pause, {r['en_attente']} retenues "
               f"par le tampon ; non echues servies : {r['non_echues']} ; decisions : "
               f"{r['decisions']} ; PR ouvertes : "
               f"{r['prs_ouvertes']} ; parents : {r['parents']}."),
              f"Ordre : {r['ordre']}.",
              (f"Historique : {hist} ; {h['prs_lues']} PR fusionnees lues, filigrane "
               f"{h['filigrane']}, {r['pages_lues']} pages ce tirage."),
              (f"Couverture : {c['sans_pr_effective']} issues sans PR effective, "
               f"{c['attente_plus_de_14j']} attendent depuis plus de 14 j sur {c['actives']} ; "
               f"plus longue attente #{pl.get('numero')} (depuis "
               f"{str(pl.get('depuis'))[:10]}, {pl.get('source')}) ; "
               f"{c['grains_crees_depuis_14j']} grains sur {c['grains']} crees depuis "
               f"moins de 14 j ; cadences sous 7 j : {c['cadences_sous_7j'] or 'aucune'}."),
              (f"Monoculture {mono['heures']} h : {mono['fusions']} PR effectives fusionnees ; "
               f"en tete : {top}."),
              ""]
    # La ligne de couverture D.7 (#29540, T5) : metriques et seuils, apres la
    # ligne de couverture historique, avant la monoculture.
    if c.get("d7"):
        lignes.insert(4, tapis_couverture.ligne(c["d7"]))
    # L'alarme de monoculture (#29540, T3-b) : ses motifs et ses exclusions ne
    # sont jamais silencieux, comme un tampon ecarte.
    al = r.get("alarme")
    if al and al.get("active"):
        excl = ", ".join(f"#{n}" for n in al.get("exclues") or []) or "aucune"
        lignes.append(f"Alarme monoculture {al['heures']} h : "
                      f"{' ; '.join(al['motifs'])} ; exclues au tirage : {excl}.")
    # Le journal du tampon public : un tampon ecarte n'est jamais silencieux.
    for j in (r.get("tampons") or {}).get("journal") or ():
        lignes.append(f"Tampon #{j['numero']} -- {j['verdict']} (lane {j['lane'] or '?'}, "
                      f"{j['quand'] or '?'}) : {j['motif']}")
    # Les files d'actions par role (D.5, #29540 T4-b) : avant les grains, pour
    # que la tete bloquee ait son action avant sa ligne de detail.
    fa = r.get("files_actions")
    if fa:
        lignes.append(tapis_files.texte(fa))
        lignes.append("")
    for titre, liste in (("Grains (files des workers)", r["grains"]),
                         ("Conteneurs a decouper (coordinateur)", r["conteneurs"])):
        lignes.append(titre + " :")
        for i, g in enumerate(liste, 1):
            marques = []
            if g["consolidation"]:
                marques.append("consolidation")
            if not g["echue"]:
                marques.append(f"non echue, echeance {g['echeance'][:10]}")
            if not g["historique_exact"]:
                marques.append("historique incomplet")
            if g["prs_ouvertes"]:
                marques.append("PR ouverte " + ", ".join(f"#{p}" for p in g["prs_ouvertes"][:3]))
            m = f" [{' ; '.join(marques)}]" if marques else ""
            lignes.append(f"{i:3d}. #{g['numero']} attend depuis {g['attente_depuis'][:10]} "
                          f"({g['source']}), creee {g['creee'][:10]}{m} {g['titre'][:80]}")
        lignes.append("")
    return "\n".join(lignes)
