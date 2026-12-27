"""Tests du verdict « session residuelle » (#30898) -- un porteur VIVANT mais MUET.

Le constat de l'issue : `check_lane_lock` rendait ROUGE « session-double » des
que le PID qui portait le verrou etait VIVANT. Or une conversation VS Code
abandonnee garde son `claude.exe` en vie (l'extension cree un processus par
conversation et ne tue pas les anciens). Le verrou designait alors un
processus muet, et la lane se gelait sans que personne d'autre ne la pilote :
trois lanes gelees en 24 h (po-2027:CoursIA-2, po-2026:CoursIA-2,
ai-01:CoursIA-2).

Ce que ces tests pinnent :

* le discriminant mesure : la DERNIERE ECRITURE du transcript de la session
  du porteur (`~/.claude/projects/<slug>/<session>.jsonl`) ;
* un porteur vivant dont le transcript est muet depuis plus de deux periodes
  du cron = AMBER `session-residuelle`, PAS ROUGE, et PAS un vert ;
* le verrou du porteur muet n'est NI repris NI supprime sans option
  explicite ; l'option ecrase l'entree de la lane, en conservant une copie,
  et ne s'applique qu'a ce verdict-la ;
* fail-closed conserve : une session dont le transcript est introuvable ou
  muet depuis peu reste un ROUGE `session-double` (on ne degrade pas un
  doublon reel en « residuel ») ;
* le champ `session` du verrou est desormais RENSEIGNE a la prise, y compris
  quand `CLAUDE_SESSION_ID` est vide (mesure du 09/12 sur ce poste : c'est
  `CLAUDE_CODE_SESSION_ID` qui porte l'ID).

Les discriminations ecartees sont mesurees, pas supposees : le processeur ne
distingue pas les deux processus sous l'hote d'extensions (06/12, 18:51Z-
19:13Z : +8,3 s et +10,8 s), et la ligne de commande du porteur ne porte pas
d'UUID de session (mesure sur les 8 `claude.exe` de la machine) -- l'appel
reste donc impossible sans le champ `session` du verrou.
"""
from __future__ import annotations

import importlib.util
import json
import os
import re
import sys
from pathlib import Path

import pytest

if "session_hygiene" in sys.modules:
    session_hygiene = sys.modules["session_hygiene"]
else:
    _HERE = Path(__file__).resolve().parent
    _SCRIPT = _HERE.parent / "coordination" / "session_hygiene.py"
    _spec = importlib.util.spec_from_file_location("session_hygiene", _SCRIPT)
    session_hygiene = importlib.util.module_from_spec(_spec)
    sys.modules["session_hygiene"] = session_hygiene
    _spec.loader.exec_module(session_hygiene)

LANE = "myia-po-2026:CoursIA-3"
VERROU = ".tmp/lane-session.json"
HEURE = 1_800_000_000.0  # instant de reference des tests


def _etat_par_pid(fronteau: dict):
    """Un faux `pid_etat` pilote par table : PID -> (vivant, creation epoch s)."""
    def etat(pid):
        return fronteau.get(pid, (False, None))
    return etat


def _projets(tmp_path: Path, monkeypatch) -> Path:
    """Redirige la racine des transcripts vers un temporaire."""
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


def _poser_verrou(root: Path, lane: str, pid: int, session: str,
                  debut_proc=1.0, debut: str = "2026-12-06T19:18:00Z") -> None:
    path = root / VERROU
    path.parent.mkdir(parents=True, exist_ok=True)
    verrous = {}
    if path.exists():
        try:
            verrous = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            verrous = {}
    verrous[lane] = {"pid": pid, "debut": debut, "debut_proc": debut_proc,
                     "session": session, "proc": "claude.exe", "machine": "test"}
    path.write_text(json.dumps(verrous), encoding="utf-8")


# --- le verdict AMBER : porteur vivant, transcript muet ----------------------


def test_porteur_vivant_au_transcript_muet_donne_un_amber_residuel(tmp_path, monkeypatch):
    """Le cas de l'issue : le processus vit, sa session ne parle plus.

    Le verdict n'est plus « une SECONDE session tourne » (ROUGE, sans issue) :
    c'est « le verrou designe une conversation abandonee » (AMBER, avec un
    geste nomme). Le verifier n'est PAS repris : le porteur muet existe
    encore, et le verdict ne pretends pas qu'il a disparu.
    """
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-muette", HEURE - 40 * 3600.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-muette")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert len(checks) == 1
    assert checks[0].name == "session-residuelle"
    assert checks[0].level == session_hygiene.AMBER
    assert "MUETTE" in checks[0].detail
    assert "54920" in checks[0].detail
    assert checks[0].data["autre_pid"] == 54920
    assert checks[0].data["session"] == "sess-muette"
    # le remede nomme la preuve a produire, il ne la presume pas
    assert "c0276" in checks[0].fix

    entree = json.loads((tmp_path / VERROU).read_text(encoding="utf-8"))[LANE]
    assert entree["pid"] == 54920, "le verrou du porteur muet n'est pas repris"


def test_session_muette_mais_recent_reste_un_amber_session_double(tmp_path, monkeypatch):
    """Fail-closed : un transcript ecrit il y a 10 min ne prouve aucun mutisme.

    Un doublon reel (deux sessions qui ecrivent) n'est pas CONFONDU avec un
    porteur muet : le constat garde le nom `session-double`. Depuis #33188 il
    est AMBER -- la degradee (nom `session-residuelle`) ne vaut que pour un
    porteur dont l'activite est PROUVEE nulle.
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


def test_session_sans_transcript_reste_un_amber_session_double(tmp_path, monkeypatch):
    """Fail-closed : pas de transcript = aucune preuve de mutisme -> AMBER.

    Le disque des transcripts peut etre purge, le projet renomme, ou la
    session venir d'un autre poste : dans ces cas l'organe ne degrade rien.
    """
    _projets(tmp_path, monkeypatch)
    _poser_verrou(tmp_path, LANE, 54920, "sess-inconnue")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER


def test_verrou_sans_session_reste_un_amber_session_double(tmp_path, monkeypatch):
    """Un verrou ancien, dont le champ `session` est vide, n'est PAS degrade.

    C'est le cas mesure du 06/12 (PID 54920, session vide) : sans la session,
    aucun transcript n'est designable, donc aucune preuve de mutisme.
    """
    _projets(tmp_path, monkeypatch)
    _poser_verrou(tmp_path, LANE, 54920, "")
    path = tmp_path / VERROU
    verrous = json.loads(path.read_text(encoding="utf-8"))
    verrous[LANE]["session"] = ""
    path.write_text(json.dumps(verrous), encoding="utf-8")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))

    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER


# --- l'option de reprise explicite -------------------------------------------


def test_reprise_explicite_remplace_l_entree_et_conserve_une_copie(tmp_path, monkeypatch):
    """Le geste provisoire de la decision c0276 : reprise sur option ecrite.

    L'entree de la lane passe a la session qui reprend, une copie du verrou
    d'origine est ecrite AVANT, et les entrees des AUTRES lanes sont
    preservees.
    """
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-muette", HEURE - 40 * 3600.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-muette")
    path = tmp_path / VERROU
    verrous = json.loads(path.read_text(encoding="utf-8"))
    verrous["autre-lane:CoursIA"] = {"pid": 4242, "debut": "2026-12-01T00:00:00Z",
                                     "debut_proc": 1.0, "session": "x",
                                     "proc": "claude.exe", "machine": "test"}
    path.write_text(json.dumps(verrous), encoding="utf-8")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}), reprendre=True)

    assert checks[0].name == "session-residuelle"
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
    _ecrire_transcript(base, slug, "sess-muette", HEURE - 40 * 3600.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-muette")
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

    assert checks[0].name == "session-residuelle"
    assert checks[0].level == session_hygiene.AMBER
    assert "sauvegarde impossible" in checks[0].detail
    assert checks[0].data["reprise"] is False
    assert checks[0].data["sauvegarde"] == "echec"
    assert checks[0].data["verrou_intact"] is True
    assert json.loads(path.read_text(encoding="utf-8")) == verrous_avant
    assert not list(path.parent.glob("lane-session.json.bak-*"))


def test_reprise_explicite_ne_degrade_pas_un_vrai_doublon(tmp_path, monkeypatch):
    """L'option ne degrade JAMAIS un doublon reel : le constat garde le nom
    `session-double` (AMBER depuis #33188), jamais `session-residuelle`."""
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


# --- le champ `session` du verrou --------------------------------------------


def test_le_verrou_enregistre_la_session_meme_sans_chaude_session_id(tmp_path, monkeypatch):
    """Second defaut de l'issue : le champ `session` etait vide a la prise.

    Sur ce poste, `CLAUDE_SESSION_ID` est vide et `CLAUDE_CODE_SESSION_ID`
    porte l'ID reel : sans le second, le verrou s'ecrit sans session et le
    diagnostic du muet devient impossible pour les verrous poses ensuite.
    """
    monkeypatch.delenv("CLAUDE_SESSION_ID", raising=False)
    monkeypatch.setenv("CLAUDE_CODE_SESSION_ID", "sess-codee-session")

    session_hygiene.check_lane_lock(tmp_path, LANE, pid=100, maintenant=HEURE,
                                    etat_pid=_etat_par_pid({}))

    entree = json.loads((tmp_path / VERROU).read_text(encoding="utf-8"))[LANE]
    assert entree["session"] == "sess-codee-session"


def test_le_verrou_prefere_la_session_explicite(tmp_path, monkeypatch):
    """Une session passee en argument prime sur l'environnement."""
    monkeypatch.setenv("CLAUDE_CODE_SESSION_ID", "sess-codee-session")

    session_hygiene.check_lane_lock(tmp_path, LANE, pid=100,
                                    session_id="sess-explicite", maintenant=HEURE,
                                    etat_pid=_etat_par_pid({}))

    entree = json.loads((tmp_path / VERROU).read_text(encoding="utf-8"))[LANE]
    assert entree["session"] == "sess-explicite"


# --- le seuil et le slug ----------------------------------------------------


def test_le_seuil_de_silence_est_parametrable(tmp_path, monkeypatch):
    """Le seuil (deux periodes de cron) est une constante lisible, pas un litteral."""
    assert session_hygiene.SESSION_MUET_HEURES >= 4.0
    monkeypatch.setattr(session_hygiene, "SESSION_MUET_HEURES", 1.0)
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    _ecrire_transcript(base, slug, "sess-muette", HEURE - 2 * 3600.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-muette")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))
    assert checks[0].name == "session-residuelle"


@pytest.mark.skipif(os.name != "nt",
                    reason="convention de slug mesuree sur la machine Windows")
def test_le_slug_du_projet_suit_la_convention_mesuree():
    """`d:\\Dev\\CoursIA-3` -> `d--Dev-CoursIA-3` (convention mesuree, cf
    `measure_autoloaded_harness.memory_slug`).

    Le chemin est ancre sur un LECTEUR Windows : il n'est absolu que sur une
    machine Windows. Sous POSIX, `os.path.abspath` le re-ancrerait sur le
    repertoire courant du runner -- le slug mesure ne serait alors pas
    definie. Meme cadrage que les trois tests jumeaux de `memory_slug`
    (`scripts/tests/test_measure_autoloaded_harness.py`).
    """
    assert session_hygiene.slug_projet(Path("d:/Dev/CoursIA-3")) == "d--Dev-CoursIA-3"


def test_le_slug_du_projet_suit_la_convention_mesuree_sur_une_racine_absolue(tmp_path, monkeypatch):
    """La convention de remplacement, elle, vaut partout : tout caractere qui
    n'est ni alphanumerique ni `-` devient `-`, chemin ABSOLU de la machine.

    Le chemin fourni ici est deja absolu dans les deux mondes (il ne depend
    pas du repertoire courant), donc l'attente ne depend pas de l'OS : elle
    verifie la regle, pas une convention propre a une plateforme.
    """
    monkeypatch.chdir(tmp_path)
    racine = Path(tmp_path.anchor) / "dev" / "CoursIA-3"
    attendu = re.sub(r"[^A-Za-z0-9-]", "-", str(racine))
    assert session_hygiene.slug_projet(racine) == attendu
    assert session_hygiene.slug_projet(racine).endswith("-dev-CoursIA-3")


def test_le_transcript_est_retrouve_dans_un_autre_repertoire_projet(tmp_path, monkeypatch):
    """Le porteur peut venir d'un checkout voisin : on cherche dans tous les
    repertoires de `~/.claude/projects`, pas seulement celui du projet courant."""
    base = _projets(tmp_path, monkeypatch)
    _ecrire_transcript(base, "d--Dev-CoursIA-2", "sess-voisine", HEURE - 40 * 3600.0)
    _poser_verrou(tmp_path, LANE, 54920, "sess-voisine")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))
    assert checks[0].name == "session-residuelle"


def test_un_transcript_illisible_ne_prouve_aucun_mutisme(tmp_path, monkeypatch):
    """Un fichier de transcript qu'on ne peut pas statuer ne prouve rien."""
    base = _projets(tmp_path, monkeypatch)
    slug = session_hygiene.slug_projet(tmp_path)
    fichier = _ecrire_transcript(base, slug, "sess-muette", HEURE - 40 * 3600.0)
    fichier.unlink()
    _poser_verrou(tmp_path, LANE, 54920, "sess-muette")

    checks = session_hygiene.check_lane_lock(
        tmp_path, LANE, pid=100, session_id="sess-moi", maintenant=HEURE,
        etat_pid=_etat_par_pid({54920: (True, 1.0)}))
    assert checks[0].name == "session-double"
    assert checks[0].level == session_hygiene.AMBER
