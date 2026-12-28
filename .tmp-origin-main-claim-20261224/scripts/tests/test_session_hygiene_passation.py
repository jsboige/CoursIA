"""Tests de la reconnaissance d'une PASSATION RENDUE (#33023).

Le constat de l'issue (mesure firsthand, lane `myia-po-2026:CoursIA`, 19/12) :
apres une passation rendue -- `[HANDOVER]` publie, cron supprime, `CronList`
vide, aucune ecriture de l'ancienne session apres -- la session de reprise
s'est trouvee face a un ROUGE `session-double` pendant les HUIT HEURES que le
seuil de mutisme met a se vider. La session qui reprend ne pouvait pas
produire le correctif : elle etait sous le verdict qu'il fallait reparer.

Ce que ces tests pinnent :

* la reconnaissance exige TROIS faits mesures (la fiche de passation nomme la
  lane ET l'ID de session du verrou, elle est posterieure a la prise, le
  porteur n'a rien ecrit depuis) : un seul manquant = le verdict reste celui
  d'un vrai doublon ;
* le cas d'un VRAI doublon (deux sessions actives, sans passation) reste
  ROUGE : temoin de non-regression du fail-closed ;
* le verdict degrade n'ecrit AUCUN verrou : la reprise reste un geste
  explicite (`--reprendre-verrou`), qui ecrit une copie de sauvegarde et
  preserve les entrees des autres lanes ;
* aucun processus n'est arrete : l'organe ne tue rien, il nomme.

Les discriminating tests pinnent l'AMBIGUITE du prefixe de fiche
(`myia-po-2026:CoursIA` est un prefixe de `myia-po-2026:CoursIA-3`) : la
mention de lane se compare en entier, jamais par sous-chaine.
"""
from __future__ import annotations

import importlib.util
import json
import os
import sys
import time
from pathlib import Path

if "session_hygiene" in sys.modules:
    session_hygiene = sys.modules["session_hygiene"]
else:
    _HERE = Path(__file__).resolve().parent
    _SCRIPT = _HERE.parent / "coordination" / "session_hygiene.py"
    _spec = importlib.util.spec_from_file_location("session_hygiene", _SCRIPT)
    session_hygiene = importlib.util.module_from_spec(_spec)
    sys.modules["session_hygiene"] = session_hygiene
    _spec.loader.exec_module(session_hygiene)

LANE = "myia-po-2026:CoursIA"
VERROU = ".tmp/lane-session.json"
HEURE = 1_800_000_000.0  # instant de reference des tests


def _etat_par_pid(fronteau: dict):
    """Un faux `pid_etat` pilote par table : PID -> (vivant, creation epoch s)."""
    def etat(pid):
        return fronteau.get(pid, (False, None))
    return etat


def _projets(tmp_path: Path, monkeypatch) -> Path:
    """Redirige la racine des transcripts et des fiches vers un temporaire."""
    base = tmp_path / "projets"
    base.mkdir(parents=True, exist_ok=True)
    monkeypatch.setattr(session_hygiene, "PROJETS_HARNESS", base)
    return base


def _ecrire_transcript(base: Path, slug: str, session: str, dernier_ecriture: float) -> Path:
    dossier = base / slug
    dossier.mkdir(parents=True, exist_ok=True)
    fichier = dossier / f"{session}.jsonl"
    fichier.write_text('{"type":"session-owner"}\n', encoding="utf-8")
    os.utime(fichier, (dernier_ecriture, dernier_ecriture))
    return fichier


def _ecrire_fiche(base: Path, slug: str, nom: str, texte: str, mtime: float) -> Path:
    dossier = base / slug / "memory"
    dossier.mkdir(parents=True, exist_ok=True)
    fichier = dossier / nom
    fichier.write_text(texte, encoding="utf-8")
    os.utime(fichier, (mtime, mtime))
    return fichier


def _iso(epoch: float) -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(epoch))


def _poser_verrou(root: Path, lane: str, pid: int, session: str,
                  debut_proc: float = 1.0, debut: str | None = None) -> None:
    path = root / VERROU
    path.parent.mkdir(parents=True, exist_ok=True)
    verrous = {}
    if path.exists():
        try:
            verrous = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            verrous = {}
    verrous[lane] = {"pid": pid, "debut": debut or _iso(HEURE - 7200),
                     "debut_proc": debut_proc, "session": session,
                     "proc": "claude.exe", "machine": "test"}
    path.write_text(json.dumps(verrous), encoding="utf-8")


def _fiche_passation(lane: str = LANE, session: str = "sess-ancien") -> str:
    """Le texte d'une fiche de passation qui nomme la lane ET la session."""
    return (
        "# Passation — lane `" + lane + "`\n\n"
        "La session `" + session + "` rend la main : cron supprime, `CronList` "
        "vide, aucune ecriture apres.\n"
    )


# --- la reconnaissance : le ROUGE devient un AMBER nomme ---------------------


def test_une_passation_rendue_ne_reste_pas_un_rouge_session_double(tmp_path, monkeypatch):
    """Le cas de l'issue : la session de reprise n'est pas un second pilote.

    Le processus du porteur est VIVANT (l'extension VS Code ne tue pas les
    processus des conversations fermees), sa session a rendu la main, et le
    verdict ne peut pas rester « une SECONDE session tourne » : il n'a pas
    d'issue, et il a bloque la lane pendant huit heures.
    """
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-ancien", HEURE - 3600.0)
    _ecrire_fiche(base, slug, "handover-myia-po-2026-CoursIA.md",
                  _fiche_passation(), HEURE - 1800.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-ancien")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert len(checks) == 1
    assert checks[0].name == "session-passation"
    assert checks[0].level == session_hygiene.AMBER
    assert "RENDU LA MAIN" in checks[0].detail
    assert checks[0].data["passation"] is True
    assert checks[0].data["fiche"] == "handover-myia-po-2026-CoursIA.md"

    # le verdict degrade n'ecrit AUCUN verrou
    entree = json.loads((tmp_path / VERROU).read_text(encoding="utf-8"))[LANE]
    assert entree["pid"] == 54920, "un verdict degrade ne reprend pas le verrou"


def test_un_vrai_doublon_sans_passation_reste_amber(tmp_path, monkeypatch):
    """Temoin de non-regression : deux sessions actives ne sont PAS confondues
    avec une passation.

    Aucune fiche de passation : le constat porte le nom `session-double`.
    Depuis #33188 il est AMBER (une information, pas un blocage) -- mais il
    ne doit surtout pas porter le nom `session-passation`, qui reserve la
    degradee a une passation PROUVEE.
    """
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-active", HEURE - 600.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-active")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER


def test_un_vrai_doublon_est_amber_meme_avec_l_option_de_reprise(tmp_path, monkeypatch):
    """L'option ecrite ne change rien a un doublon reel.

    Depuis #33188 le doublon vivant est AMBER et PRIS (copie de sauvegarde
    ecrite avant), que l'option soit posee ou non : l'option ne degrade
    jamais, elle ne fait qu'autoriser la reprise des cas deja degrades.
    """
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-active", HEURE - 600.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-active")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}), reprendre=True)

    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER
    entree = json.loads((tmp_path / VERROU).read_text(encoding="utf-8"))[LANE]
    assert entree["pid"] == 100, "la session courante prend le verrou (#33188)"
    sauvegardes = list((tmp_path / ".tmp").glob("lane-session.json.bak-*"))
    assert len(sauvegardes) == 1, "la copie de sauvegarde precede la reprise"


# --- les trois faits exiges ---------------------------------------------------


def test_une_fiche_sans_l_id_de_session_ne_prouve_rien(tmp_path, monkeypatch):
    """La fiche doit nommer la session du verrou, pas seulement la lane."""
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-ancien", HEURE - 3600.0)
    _ecrire_fiche(base, slug, "handover-myia-po-2026-CoursIA.md",
                  _fiche_passation(session="sess-autre"), HEURE - 1800.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-ancien")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER


def test_une_fiche_anterieure_a_la_prise_ne_prouve_rien(tmp_path, monkeypatch):
    """Une fiche ecrite AVANT la prise du verrou ne dit rien de ce verrou."""
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-ancien", HEURE - 3600.0)
    _ecrire_fiche(base, slug, "handover-myia-po-2026-CoursIA.md",
                  _fiche_passation(), HEURE - 9000.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-ancien", debut=_iso(HEURE - 7200))

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER


def test_un_porteur_qui_a_ecrit_apres_la_fiche_ne_prouve_rien(tmp_path, monkeypatch):
    """Le porteur a encore ecrit apres la passation : la lane peut etre tenue.

    La tolerance (30 min) couvre la queue normale de la session qui rend la
    main ; au-dela, la passation n'est pas etablie et le ROUGE tient.
    """
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-ancien", HEURE - 600.0)
    _ecrire_fiche(base, slug, "handover-myia-po-2026-CoursIA.md",
                  _fiche_passation(), HEURE - 3600.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-ancien")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER


def test_la_fiche_d_une_autre_lane_ne_prouve_rien(tmp_path, monkeypatch):
    """L'ambiguite du prefixe : `myia-po-2026:CoursIA` est un prefixe de
    `myia-po-2026:CoursIA-3`.

    La fiche de la lane voisine partage le prefixe du nom de fichier ET
    contient la mention de lane de la voisine. La comparaison se fait en
    ENTIER : la fiche voisine n'etablit rien pour la lane visee.
    """
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-ancien", HEURE - 3600.0)
    _ecrire_fiche(base, slug, "handover-myia-po-2026-CoursIA-3.md",
                  _fiche_passation(lane="myia-po-2026:CoursIA-3", session="sess-ancien"),
                  HEURE - 1800.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-ancien")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER


def test_un_transcript_illisible_ne_prouve_rien(tmp_path, monkeypatch):
    """Fail-closed : sans transcript du porteur, aucune preuve d'activite nulle."""
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_fiche(base, slug, "handover-myia-po-2026-CoursIA.md",
                  _fiche_passation(), HEURE - 1800.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-ancien")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER


# --- le geste explicite : reprendre le verrou --------------------------------


def test_la_reprise_explicite_remplace_l_entree_et_conserve_une_copie(tmp_path, monkeypatch):
    """Le geste demande par le verdict : reprendre le verrou, avec une preuve.

    L'entree de la lane passe a la session qui reprend, une copie du verrou
    d'origine est ecrite AVANT, et les entrees des AUTRES lanes sont
    preservees.
    """
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-ancien", HEURE - 3600.0)
    _ecrire_fiche(base, slug, "handover-myia-po-2026-CoursIA.md",
                  _fiche_passation(), HEURE - 1800.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-ancien")
    path = tmp_path / VERROU
    verrous = json.loads(path.read_text(encoding="utf-8"))
    verrous["autre-lane:CoursIA"] = {"pid": 4242, "debut": _iso(HEURE - 100000),
                                     "debut_proc": 1.0, "session": "x",
                                     "proc": "claude.exe", "machine": "test"}
    path.write_text(json.dumps(verrous), encoding="utf-8")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}), reprendre=True)

    assert checks[0].name == "session-passation"
    assert checks[0].data.get("reprise") is True

    ecrit = json.loads(path.read_text(encoding="utf-8"))
    assert ecrit[LANE]["pid"] == 100, "le verrou est repris par la session courante"
    assert ecrit[LANE]["session"] == "sess-moi"
    assert ecrit["autre-lane:CoursIA"]["pid"] == 4242, "les autres lanes sont preservees"

    sauvegardes = list((tmp_path / ".tmp").glob("lane-session.json.bak-*"))
    assert sauvegardes, "une copie du verrou d'origine doit exister"
    avant = json.loads(sauvegardes[0].read_text(encoding="utf-8"))
    assert avant[LANE]["pid"] == 54920, "la copie porte l'entree d'origine"


def test_echec_copie_refuse_la_reprise_et_preserve_le_verrou(tmp_path, monkeypatch):
    """Sans backup ecrit, la reprise ne doit modifier aucune entree."""
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-ancien", HEURE - 3600.0)
    _ecrire_fiche(base, slug, "handover-myia-po-2026-CoursIA.md",
                  _fiche_passation(), HEURE - 1800.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-ancien")
    path = tmp_path / VERROU
    verrous_avant = json.loads(path.read_text(encoding="utf-8"))
    write_text = Path.write_text

    def ecriture_securisee(self, *args, **kwargs):
        if self.name.startswith("lane-session.json.bak-"):
            raise OSError("backup indisponible")
        return write_text(self, *args, **kwargs)

    monkeypatch.setattr(Path, "write_text", ecriture_securisee)
    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}), reprendre=True)

    assert checks[0].name == "session-passation"
    assert checks[0].level == session_hygiene.AMBER
    assert "sauvegarde impossible" in checks[0].detail
    assert checks[0].data["reprise"] is False
    assert json.loads(path.read_text(encoding="utf-8")) == verrous_avant
    assert not list(path.parent.glob("lane-session.json.bak-*"))
