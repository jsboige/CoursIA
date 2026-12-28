"""La lecture des citations des commits MERGES (#27393).

Le module `coordination.tapis_citations_merges` transforme la sortie d'un
`git log --format=...` en `{numero: [citations]}`. Chaque citation porte deux
faux :

- `ferme` : le commit **cloture** le grain (mot de fermeture, ou portee du
  sujet) ;
- `canonique` : le lien qui cite le grain est **canonique** (`See #N`,
  `Closes #N`, `Fix(portee,#N)`) -- c'est lui qui porte la CLE DE SERVICE.
  Une mention en prose (`(#N)`) ne couvre rien.

Le module est extrait de `gh_bulk.py` (qui reste le seul module qui lance
`git`) pour tenir le plafond de lignes de ce dernier.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_canon
from coordination import tapis_citations_merges as tcm
from coordination.tapis_citations_merges import des_commits_merges


def _record(sha: str, ts: str, sujet: str, corps: str = "") -> str:
    """Un record au format du `git log` de `gh_bulk`."""
    return "\x1e" + "\x1f".join([sha, ts, sujet, corps])


def test_une_mention_en_prose_ne_couvre_pas_le_grain():
    """`(#2001)` est une mention, pas un lien : `canonique` est faux."""
    texte = _record("a" * 12, "1762896000", "Add(y): autre (#2001)")
    cites = des_commits_merges(texte)
    assert cites[2001][0]["canonique"] is False
    assert cites[2001][0]["ferme"] is False


def test_un_lien_canonique_couvre_le_grain():
    """`See #N`, `Closes #N` et `Fix(portee,#N)` couvrent : `canonique` est vrai."""
    for corps in ("See #42", "Closes #42", "Fix(coordination,#42): le grain",
                  "Part of #42"):
        cites = des_commits_merges(_record("b" * 12, "1762896000", "Sujet", corps))
        assert cites[42][0]["canonique"] is True, corps


def test_un_lien_canonique_ne_clot_pas_le_grain():
    """Couvrir n'est pas cloturer : `See #N` laisse `ferme` faux."""
    cites = des_commits_merges(_record("c" * 12, "1762896000", "Sujet", "See #42"))
    assert cites[42][0]["ferme"] is False
    assert cites[42][0]["canonique"] is True


def test_un_mot_de_fermeture_cloture_le_grain():
    cites = des_commits_merges(_record("d" * 12, "1762896000", "Sujet", "Closes #42"))
    assert cites[42][0]["ferme"] is True


def test_la_portee_du_sujet_cloture_le_grain():
    """`type(zone,#N):` -- le tag du grain -- ferme aussi."""
    cites = des_commits_merges(_record("e" * 12, "1762896000", "Fix(tapis,#42): le grain"))
    assert cites[42][0]["ferme"] is True


def test_la_date_est_au_second_et_en_utc():
    cites = des_commits_merges(_record("f" * 12, "1762905600", "Sujet", "See #42"))
    assert cites[42][0]["date"] == "2025-11-12T00:00:00Z"


def test_un_record_incomplet_est_ignore():
    """Un record sans horodatage lisible ne porte aucune citation."""
    assert des_commits_merges("\x1e" + "\x1f".join(["a" * 12, "pas-un-ts", "Sujet"])) == {}


def test_le_sha_est_conserve():
    cites = des_commits_merges(_record("0123abcd", "1762896000", "Sujet", "See #42"))
    assert cites[42][0]["sha"] == "0123abcd"


# --- #24824 : un balayage des liens canoniques par COMMIT --------------------
#
# Avant : `est_canonique(message, num)` reparsait le TEXTE ENTIER pour chaque
# numero cite. Mesure du 30/11 sur le tirage du tapis (574 issues) : 18 822
# balayages pour 3,6 s -- le balayage etait le premier poste de calcul local
# du tirage. Apres : le texte est balaye UNE fois par commit.
#
# `est_canonique(t, n)` vaut `str(n) in {str(x) for x in liens_canoniques(t)}`,
# soit l'appartenance de `n` a l'ensemble des liens canoniques du texte : le
# verdict est identique, et le calcul est borne au nombre de commits.

#: Des messages qui couvrent les formes du depot : le lien canonique, la
#: forme composee, la mention nue, la portee du sujet, et les fermetures.
MESSAGES = [
    ("sha1", "Docs(coordination,#24824): le balayage des liens canoniques", ""),
    ("sha2", "Docs(coordination): une reprise",
     "Reprise du travail sur #24824.\n\nCloses #24824"),
    ("sha3", "Fix(ci,#12345): une correction", "Le corps cite #999 et #24824."),
    ("sha4", "Docs(readme): une mention", "Cf. #24824 et Refs #777."),
    ("sha5", "Fix(lean,#42): portee dans le sujet", "Le corps ne cite rien."),
    ("sha6", "Docs: plusieurs liens", "See #1, See #2 et Part of #3, plus #4."),
    ("sha7", "Docs: forme composee dans le corps", "Le portee est Fix(zone,#55)."),
    ("sha8", "Docs: numero a zero", "See #0 et See #012."),
    ("sha9", "Docs: lien colle", "See#24824 sans espace, et See  #24824 avec."),
]


def _texte_complet() -> str:
    return "".join(_record(sha, "1762896000", sujet, corps)
                   for sha, sujet, corps in MESSAGES)


def _reference(texte: str) -> dict:
    """L'IMPLEMENTATION D'AVANT, ecrite a la main dans le test.

    Elle utilise `tapis_canon.est_canonique` (la fonction d'origine, qui
    reparait le texte) : c'est la reference contre laquelle le nouveau code
    est compare -- le critere de l'issue : « toute memoisation doit etre
    mesuree par egalite de verdict ».
    """
    out: dict[int, list[dict]] = {}
    for record in texte.split("\x1e"):
        parts = record.strip("\n").split("\x1f", 3)
        if len(parts) < 3 or not parts[1].strip().isdigit():
            continue
        message = "\n".join(parts[2:])
        for num in sorted({int(n) for n in tcm._CITATION_RE.findall(message)}):
            out.setdefault(num, []).append(
                {"sha": parts[0], "sujet": parts[2],
                 "canonique": tapis_canon.est_canonique(message, num)})
    return out


def test_le_verdict_est_identique_a_la_reference():
    """Le nouveau balayage rend le meme verdict, citation par citation."""
    nouveau = des_commits_merges(_texte_complet())
    reference = _reference(_texte_complet())
    assert set(nouveau) == set(reference), (
        f"jeux de numeros differents : {sorted(nouveau)} vs {sorted(reference)}")
    for num, entrees in nouveau.items():
        for nouvelle, attendue in zip(entrees, reference[num]):
            assert nouvelle["canonique"] == attendue["canonique"], (
                f"le verdict canonique a change pour #{num} : "
                f"{nouvelle['canonique']} != {attendue['canonique']}")
            assert nouvelle["sha"] == attendue["sha"]
            assert nouvelle["sujet"] == attendue["sujet"]


def test_un_seul_balayage_par_commit(monkeypatch):
    """Le temoin du gain : un balayage par commit, pas par numero cite.

    Le corpus cite 16 numeros repartis sur 9 commits : l'ancien code
    balayait 16 fois, le nouveau 9. Le compteur couvre les DEUX portes --
    `tcm.liens_canoniques` (le nouveau code) et
    `tapis_canon.liens_canoniques` (l'ancien, via `est_canonique`) -- pour
    que le temoin tombe sur l'implementation d'origine ET sur celle-ci.
    """
    appels: list[str] = []
    original_tcm = getattr(tcm, "liens_canoniques", None)
    original_canon = tapis_canon.liens_canoniques

    def _compte(texte: str) -> set[int]:
        appels.append(texte)
        return original_canon(texte)

    if original_tcm is not None:
        monkeypatch.setattr(tcm, "liens_canoniques", _compte)
    monkeypatch.setattr(tapis_canon, "liens_canoniques", _compte)

    des_commits_merges(_texte_complet())
    assert len(appels) == len(MESSAGES), (
        f"un balayage par commit attendu ({len(MESSAGES)}), vu : {len(appels)}")
