"""La voie LEGERE doit prouver la livraison comme la voie lourde (#33309).

Les deux autres appelants de la meme qualification passent deja la preuve
(`tapis_prise_en_charge.py` et `tapis_vagues.py` : `preuve_gh(run)`) ; la
fenetre legee, elle, ne passait **aucune** preuve. Or
`tapis_reprise_livree.appliquer`/`decider` rendent la main aussitot quand
`preuve is None` : la doctrine de la livraison prouvee (#33316) ne jouait
donc **jamais** dans le triage leger, et la fenetre servait des issues
livrees et fusionnees -- mesure du 23/12 : #32138 et #33309, alors que la
voie lourde les ecarte (`LIVREE`, « le diff couvre le perimetre »).

Ces trois temoins sont le **temoin rouge puis vert** du cablage : ROUGE sur
le code d'avant (la fenetre sert #32138), VERT apres (elle l'ecarte, code
`LIVREE`, motif « couvre »). Le troisieme temoin verrouille le garde-fou
oppose : une PR **ouverte** n'a rien livre, l'issue reste dans la rotation.

Aucun test ne touche le reseau : `run` est un faux, le fil est monkeypatche.
"""
import json
import re
import sys
from datetime import UTC, datetime
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coordination import tapis_diff  # noqa: E402
from coordination import tapis_leger_fenetre as fenetre  # noqa: E402
from coordination import tapis_qualification as tq  # noqa: E402

LANE = "myia-ai-01:CoursIA-2"
MAINTENANT = datetime(2026, 12, 23, 15, 0, tzinfo=UTC)
CHEMIN = "scripts/coordination/tapis_diff.py"
NUMERO = 32138
PR = 33297

#: Le fil de #32138 : une livraison designee, dont la clause `paths:` est
#: couverte par le diff de la PR designee.
FIL = [
    {"createdAt": "2026-12-21T04:31:01Z", "author": {"login": "jsboige"},
     "body": f"[CLAIMED-AMEND] lane myia-ai-01:CoursIA-2 -- paths: {CHEMIN}"},
    {"createdAt": "2026-12-21T04:37:54Z", "author": {"login": "jsboige"},
     "body": f"[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #{PR} -- paths: {CHEMIN}"},
]


#: Le meme fil **sans** marqueur de livraison : aucun PR n'est designee.
FIL_SANS_LIVRAISON = [
    {"createdAt": "2026-12-21T04:31:01Z", "author": {"login": "jsboige"},
     "body": f"[CLAIMED-AMEND] lane myia-ai-01:CoursIA-2 -- paths: {CHEMIN}"},
]


def _run_faux(etat: str = "MERGED", fichiers=(CHEMIN,), appels: list | None = None,
              fil: list | None = None):
    """Un faux `run` : le fil groupe, la PR designee et son etat."""
    fil = FIL if fil is None else fil

    def run(argv, timeout):
        if appels is not None:
            appels.append(list(argv))
        requete = " ".join(argv)
        if "pr" in argv and "view" in argv:
            # La forme de la sonde : `gh pr view N --repo R --json
            # state,mergedAt,files` rend l'etat ET les fichiers en UN appel.
            return json.dumps({"state": etat,
                               "mergedAt": "2026-12-23T06:30:00Z" if etat == "MERGED" else None,
                               "files": [{"path": f} for f in fichiers]})
        if "/files" in requete:
            return json.dumps([{"filename": f} for f in fichiers])
        if "/pulls/" in requete:
            return json.dumps({"state": etat,
                               "merged_at": "2026-12-23T06:30:00Z" if etat == "MERGED" else None})
        if "issue(number:" in requete:
            alias: dict[str, dict] = {}
            for k, n in re.findall(r"i(\d+):\s*issue\(number:(\d+)\)", requete):
                alias[f"i{k}"] = {"number": int(n), "title": f"Grain {n}", "body": "",
                                  "createdAt": "2026-12-01T00:00:00Z",
                                  "updatedAt": "2026-12-01T00:00:00Z",
                                  "labels": {"nodes": []},
                                  "comments": {"totalCount": len(fil), "nodes": fil}}
            return json.dumps({"data": {"repository": alias}})
        if "graphql" in requete:
            return json.dumps({"data": {"repository": {"issues": {
                "pageInfo": {"hasNextPage": False, "endCursor": "c"},
                "nodes": []}}}})
        return "[]"
    return run


def _fil(monkeypatch, fil=None):
    """Le fil complet de l'issue : il tranche, pas la fenetre des 12."""
    vus: list[int] = []

    def faux_fil(repo, number):
        vus.append(number)
        return list(FIL if fil is None else fil)

    monkeypatch.setattr(tq.tapis_fenetre.gh_snapshot, "fetch_issue_comments", faux_fil)
    return vus


def test_la_fenetre_legere_ecarte_une_issue_livree_et_fusionnee(monkeypatch):
    """Une livraison prouvee retire l'issue de la rotation, comme dans la
    voie lourde : la fenetre legee servait #32138 (#33309)."""
    _fil(monkeypatch)
    grain = SimpleNamespace(numero=NUMERO, notes=[])
    file, qualif, erreur = fenetre.qualifier([grain], LANE, MAINTENANT, 45, [],
                                              _run_faux())
    assert erreur is None
    assert file == [], "une livraison prouvee ne se sert pas"
    ecartees = qualif["ecartees"]
    assert ecartees, "le refus doit etre affiche"
    assert ecartees[0]["numero"] == NUMERO
    assert ecartees[0]["code"] == "LIVREE"
    assert "couvre" in ecartees[0]["motif"]


def test_la_fenetre_legere_converge_avec_la_voie_lourde(monkeypatch):
    """Les deux voies de la MEME qualification doivent dire la meme chose.

    La voie lourde (`tapis_prise_en_charge.py`) passe la preuve ; la fenetre
    legee ne la passait pas. Elles divergeaient sur un grain livre : l'une
    l'ecartait (`LIVREE`), l'autre le servait."""
    _fil(monkeypatch)
    run = _run_faux()
    grain = SimpleNamespace(numero=NUMERO, notes=[])
    file, qualif, erreur = fenetre.qualifier([grain], LANE, MAINTENANT, 45, [], run)
    assert erreur is None and file == []
    lourd = SimpleNamespace(numero=NUMERO, notes=[])
    servis, ecartees, _echecs, _arrete, _appels, _chrono = tq.qualifier(
        [NUMERO], LANE, MAINTENANT, 45, [], run,
        preuve=tapis_diff.preuve_gh(run))
    assert not servis
    assert ecartees[NUMERO]["code"] == "LIVREE"
    assert qualif["ecartees"][0]["code"] == ecartees[NUMERO]["code"], \
        "les deux voies doivent converger"


def test_la_sonde_coute_un_appel_par_pr(monkeypatch):
    """La sonde est **un appel par PR** : l'etat ET les fichiers en meme lecture.

    Mesure du 23/12 sur un tirage leger reel : dix appels pour trois PR
    (`/pulls/N/files` puis `/pulls/N`), soit 7,6 s -- de quoi faire sortir
    des grains de la fenetre par echeance, alors que rien ne les avait
    ecarte. Une preuve qui se paie trop cher affame la rotation."""
    appels: list[list[str]] = []
    _fil(monkeypatch)
    grain = SimpleNamespace(numero=NUMERO, notes=[])
    fenetre.qualifier([grain], LANE, MAINTENANT, 45, [],
                       _run_faux(appels=appels))
    sondes = [a for a in appels if "view" in a and "pr" in a]
    assert len(sondes) == 1, \
        f"une PR designee doit couter UN appel, pas deux : {sondes}"


def test_la_meme_pr_nest_sondee_quune_seule_fois(monkeypatch):
    """Deux grains qui designent la **meme** PR : une seule sonde.

    La qualification relit le fil d'un grain deux fois (fenetre, puis fil
    complet) : sans memoisation, la meme PR etait relue autant de fois."""
    appels: list[list[str]] = []
    _fil(monkeypatch)
    grains = [SimpleNamespace(numero=NUMERO, notes=[]),
              SimpleNamespace(numero=NUMERO + 1, notes=[])]
    fenetre.qualifier(grains, LANE, MAINTENANT, 45, [],
                       _run_faux(appels=appels))
    sondes = [a for a in appels if "view" in a and "pr" in a]
    assert len(sondes) == 1, \
        f"la meme PR ne doit etre sondee qu'une fois : {sondes}"


def test_une_pr_fermee_sans_fusion_laisse_l_issue_dans_la_rotation(monkeypatch):
    """Garde-fou fail-CLOSED : une PR **fermee sans fusion** n'a rien livre,
    l'issue reste dans la rotation (`tapis_diff.verdict`)."""
    _fil(monkeypatch)
    grain = SimpleNamespace(numero=NUMERO, notes=[])
    file, qualif, erreur = fenetre.qualifier([grain], LANE, MAINTENANT, 45, [],
                                              _run_faux(etat="CLOSED"))
    assert erreur is None
    assert [e.numero for e in file] == [NUMERO]
    assert not qualif["ecartees"]


def test_la_preuve_ne_sonde_une_pr_que_si_un_marqueur_la_designe(monkeypatch):
    """La sonde est paresseuse : un grain sans marqueur de livraison ne
    coute aucun appel sur la PR.

    Le fil porte un claim (parimetre declare), **pas** de livraison : aucune
    PR n'est designee, donc rien a sonder -- et l'issue, non livree, reste
    dans la rotation."""
    appels: list[list[str]] = []
    _fil(monkeypatch, fil=FIL_SANS_LIVRAISON)
    grain = SimpleNamespace(numero=NUMERO, notes=[])
    file, qualif, erreur = fenetre.qualifier(
        [grain], LANE, MAINTENANT, 45, [],
        _run_faux(appels=appels, fil=FIL_SANS_LIVRAISON))
    assert erreur is None
    assert [e.numero for e in file] == [NUMERO], \
        "un grain sans livraison reste dans la rotation"
    assert not [a for a in appels if "/pulls/" in " ".join(a)], \
        "aucune PR ne doit etre sondee sans marqueur de livraison"
