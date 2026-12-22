#!/usr/bin/env python3
"""Le decoupage analyse / televersement / reprise de `.github/workflows/codeql.yml` (#30383).

Pourquoi un test structurel et pas une relecture : le defaut d'origine n'etait
pas une ligne fausse mais un **couplage** -- `analyze@v4` televersait son SARIF
dans la meme etape que l'analyse, donc un `403` de quota au televersement
detruisait un resultat deja calcule (run 47021346036, job 143981271769,
tentative 1 : analyse de 5 min, puis `API rate limit exceeded for installation`
a 03:48:50Z ; la tentative 2 a rejoue l'analyse entiere). Un futur passage qui
re-poserait `upload: always` ou qui retirerait `continue-on-error` remettrait ce
couplage sans qu'aucun test de code ne rougisse : ce fichier le rend visible.

La VOLUME 2 ajoute la reprise dans un job distinct. Mesure du 04/12 (PR
#30503, job 145429627656) : `upload-sarif@v4` refuse une seconde invocation
dans le meme job pour le meme couple (tool, category) -- « only one run of the
codeql/analyze or codeql/upload-sarif actions is allowed per job per
tool/category » -- puis `JOB_STATUS_CONFIGURATION_ERROR`. La premiere
invocation consomme le creneau MEME quand elle echoue : la reprise en seconde
etape du meme job est structurellement morte. La seule voie qui reste est un
JOB SEPARE, ou le creneau est libre, avec le SARIF transporte par ARTEFACT
(une matrice ne compose pas ses sorties : `needs.<job>.outputs.X` rend la
sortie de la DERNIERE jambe, donc l'etat par langue ne peut pas voyager par
les sorties de job).

Ce qui est verrouille :

1. l'etape `analyze` n'uploade pas elle-meme et nomme un repertoire de SARIF ;
2. le televersement est une etape distincte, non bloquante, meme `sarif_file`
   et une `category` par langage ;
3. la lecture du reset dans la jambe d'analyse passe par l'organe
   `scripts/ci/wait_quota_reset.py`, en `--dry-run` : cette jambe ne tient pas
   un runner ;
4. `upload-sarif` n'est invoque qu'UNE fois par job : l'action refuse la
   seconde invocation du meme job et du meme couple (tool, category), meme
   quand la premiere a echoue ;
5. la reprise vit dans un job DISTINCT (`upload-reprise`), qui tourne meme si
   `analyze` a echoue, et qui recoit le SARIF par un artefact ;
6. l'artefact n'est publie QUE si le televersement a echoue : sa presence est
   le marqueur « il y a quelque chose a rejouer » ;
7. le ROUGE du televersement non reussi a change de job : il vit dans la
   jambe de reprise, sinon la jambe d'analyse rouge empecherait la reprise
   de tourner ;
8. la reprise attend le reset par l'organe, SANS `--dry-run` (c'est elle qui
   precede un vrai televersement), et la borne est lisible dans le YAML ;
9. la reprise rejoue le meme `category` que la tentative 1 (le meme jeu
   d'alertes de tete), et le SARIF rejoue est isole du marqueur d'etat.

Run: python -m pytest scripts/tests/test_codeql_workflow_sarif_split.py
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

yaml = pytest.importorskip("yaml")

RACINE = Path(__file__).resolve().parents[2]
WORKFLOW = RACINE / ".github" / "workflows" / "codeql.yml"
ORGANE = RACINE / "scripts" / "ci" / "wait_quota_reset.py"

JOB_ANALYSE = "analyze"
JOB_REPRISE = "upload-reprise"


def _jobs() -> dict:
    donnees = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    assert isinstance(donnees, dict), "le workflow doit parser en mapping"
    return donnees["jobs"]


def _etapes(du_job: str = JOB_ANALYSE) -> list[dict]:
    jobs = _jobs()
    assert du_job in jobs, f"job `{du_job}` absent du workflow : {list(jobs)}"
    return jobs[du_job]["steps"]


def _etape(identifiant: str, du_job: str = JOB_ANALYSE) -> dict:
    for etape in _etapes(du_job):
        if etape.get("id") == identifiant:
            return etape
    pytest.fail(f"etape `id: {identifiant}` absente de jobs.{du_job}.steps")


def _nom_artefact(etape: dict) -> str:
    return str(etape.get("with", {}).get("name", ""))


def _branche(script: str, condition: str) -> str:
    """Le corps d'un `if ... ; then ... fi`, delimite par son `fi` de meme
    indentation. Sans ca, on confondrait la branche avec ce qui suit."""
    lignes = script.splitlines()
    for i, ligne in enumerate(lignes):
        if condition in ligne:
            profondeur = len(ligne) - len(ligne.lstrip())
            for j in range(i + 1, len(lignes)):
                candidate = lignes[j]
                if (
                    candidate.strip() == "fi"
                    and (len(candidate) - len(candidate.lstrip())) == profondeur
                ):
                    return "\n".join(lignes[i + 1 : j])
            return "\n".join(lignes[i + 1 :])
    pytest.fail(f"condition absente du script : {condition}")
    return ""


def test_l_analyse_ecrit_le_sarif_sans_televerser():
    analyze = _etape("analyze")
    assert analyze["uses"] == "github/codeql-action/analyze@v4"
    assert analyze["with"]["upload"] == "failure-only", (
        "`upload: always` remet le televersement DANS l'analyse : un 403 de "
        "quota detruirait un resultat deja calcule (#30383)"
    )
    assert analyze["with"]["output"].strip()


def test_le_televersement_est_une_etape_separee_non_bloquante():
    analyze = _etape("analyze")
    upload = _etape("upload")
    assert upload["uses"] == "github/codeql-action/upload-sarif@v4"
    assert upload.get("continue-on-error") is True, (
        "un echec de televersement doit laisser jouer l'attente et la reprise"
    )
    assert upload["with"]["sarif_file"] == analyze["with"]["output"]
    assert upload["with"]["category"].strip(), (
        "sans categorie, deux langages televerses sur la meme tete se recouvrent"
    )
    assert upload.get("if", "").find("steps.analyze.outcome") >= 0


def test_la_lecture_du_reset_ne_tient_pas_de_runner():
    """La jambe d'analyse MESURE le reset, elle ne l'attend pas.

    L'attente qui precede un vrai televersement est dans la jambe de reprise
    (cf. `test_la_reprise_attend_le_reset_par_l_organe_sans_dry_run`) : cette
    jambe ne doit pas immobiliser un runner pour rien.
    """
    attente = _etape("attente")
    commande = attente["run"]
    assert "scripts/ci/wait_quota_reset.py" in commande
    assert "--dry-run" in commande, (
        "la jambe d'analyse ne fait que nommer l'heure de reprise : attendre "
        "le reset ici retarderait le verdict sans rien televerser (04/12)"
    )
    assert "--cap-seconds" not in commande, (
        "une borne d'attente n'a pas d'objet dans cette jambe : rien n'y "
        "televerse apres elle"
    )
    assert "sleep" not in commande.replace("sleep_", ""), (
        "la duree se decide dans l'organe teste, jamais en dur ici"
    )
    assert attente.get("if", "").find("steps.upload.outcome == 'failure'") >= 0


def test_une_seule_invocation_de_upload_sarif_par_job():
    """Mesure du 04/12 (PR #30503, job 145429627656) : la reprise ajoutee par
    #30395 re-invoquait `upload-sarif` dans le meme job. L'action refuse la
    seconde invocation -- « only one run of the codeql/analyze or
    codeql/upload-sarif actions is allowed per job per tool/category » -- et le
    job rougit en `JOB_STATUS_CONFIGURATION_ERROR`. La premiere invocation
    consomme le creneau `(tool, category)` MEME quand elle echoue : toute
    seconde invocation dans le meme job est morte par construction."""
    for job in (JOB_ANALYSE, JOB_REPRISE):
        invocations = [
            e
            for e in _etapes(job)
            if e.get("uses") == "github/codeql-action/upload-sarif@v4"
        ]
        assert len(invocations) == 1, (
            f"une seule invocation de `upload-sarif` dans le job `{job}` : la "
            "seconde est refusee par l'action, meme apres un echec de la "
            "premiere (#30383)"
        )
    assert not any(
        e.get("id") == "upload_reprise" for e in _etapes(JOB_ANALYSE)
    ), (
        "la reprise en seconde etape du meme job a ete retiree : elle ne "
        "pouvait que rougir"
    )


def test_le_sarif_passe_par_un_artefact_et_non_par_les_sorties_de_job():
    """Une matrice ne compose pas ses sorties : l'etat par langue passe par
    l'artefact, dont le nom porte la langue."""
    publication = [
        e for e in _etapes(JOB_ANALYSE) if e.get("uses") == "actions/upload-artifact@v4"
    ]
    assert len(publication) == 1, (
        "la jambe d'analyse doit publier le SARIF a rejouer par un artefact"
    )
    assert "matrix.language" in _nom_artefact(publication[0]), (
        "le nom de l'artefact doit porter la langue : c'est lui qui apparie "
        "la jambe de reprise a la bonne analyse"
    )
    telechargement = [
        e
        for e in _etapes(JOB_REPRISE)
        if e.get("uses") == "actions/download-artifact@v4"
    ]
    assert len(telechargement) == 1, (
        "la jambe de reprise doit telecharger l'artefact de la reprise"
    )
    assert _nom_artefact(telechargement[0]) == _nom_artefact(publication[0]), (
        "les deux extremites doivent nommer le MEME artefact, sinon la "
        "reprise ne trouve rien a rejouer"
    )


def test_l_artefact_ne_publie_que_si_le_televersement_a_echoue():
    """La PRESENCE de l'artefact est le marqueur « il y a a rejouer ».

    Publier l'artefact inconditionnellement ferait payer le transport du
    SARIF a chaque PR, pour un rejeu qui n'a rien a rejouer dans le cas
    courant.
    """
    publication = next(
        e for e in _etapes(JOB_ANALYSE) if e.get("uses") == "actions/upload-artifact@v4"
    )
    assert "steps.upload.outcome == 'failure'" in str(publication.get("if", "")), (
        "l'artefact ne doit etre publie que si le televersement a echoue"
    )
    assert publication.get("continue-on-error") is True, (
        "un echec de publication doit etre VOI (verdict), pas un crash muet"
    )


def test_la_reprise_vit_dans_un_job_dont_le_creneau_est_libre():
    jobs = _jobs()
    assert JOB_REPRISE in jobs, (
        "la reprise doit vivre dans un job distinct : le creneau "
        "`(tool, category)` de `upload-sarif` est par job (mesure du 04/12)"
    )
    job = jobs[JOB_REPRISE]
    assert "always()" in str(job.get("if", "")), (
        "la reprise doit tourner meme si la jambe d'analyse a echoue : c'est "
        "precisement le cas qu'elle vient reprendre"
    )
    needs = job.get("needs")
    besoins = [needs] if isinstance(needs, str) else list(needs or [])
    assert JOB_ANALYSE in besoins, "la reprise doit dependre de l'analyse"
    assert job.get("permissions", {}).get("security-events") == "write", (
        "la reprise televerse le SARIF : elle a besoin du droit d'ecriture"
    )


@pytest.mark.parametrize("reprise, analyse, attendu", [
    ("", "success", False),   # tout est televerse : aucune place demandee
    ("oui", "success", True),
    ("oui", "failure", True),
    ("", "failure", True),    # une jambe a casse : comportement d'avant
])
def test_la_reprise_ne_demande_une_place_que_s_il_y_a_a_rejouer(reprise, analyse, attendu):
    """Le job de reprise durait 3 s et attendait une heure sa place (#25510)."""
    jobs = _jobs()
    sortie = jobs[JOB_ANALYSE]["outputs"]["reprise"]
    assert "steps.artefact.outcome == 'success' && 'oui' || ''" in sortie, (
        "la sortie doit suivre l'artefact : c'est lui, le marqueur"
    )
    assert _etape("artefact")["uses"] == "actions/upload-artifact@v4", (
        "`artefact` doit designer l'etape qui publie : renommee, la sortie reste "
        "vide, la reprise est sautee et le SARIF se perd sous un vert"
    )
    condition = re.fullmatch(r"\$\{\{ (.+) \}\}", jobs[JOB_REPRISE]["if"]).group(1)
    for avant, apres in (
        ("always()", "True"),
        ("needs.changes.result", "'success'"),
        ("needs.analyze.outputs.reprise", repr(reprise)),
        ("needs.analyze.result", repr(analyse)),
        ("&&", "and"),
        ("||", "or"),
    ):
        assert avant in condition, f"terme absent de la condition : {avant}"
        condition = condition.replace(avant, apres)
    assert eval(condition) is attendu


def test_le_rouge_du_televersement_non_reussi_a_change_de_job():
    """Si le rouge restait dans la jambe d'analyse, la reprise ne tournerait
    jamais : un `needs` rouge saute le job dependant, et le rouge subsisterait
    meme apres une reprise reussie."""
    verdict_analyse = next(
        (e for e in _etapes(JOB_ANALYSE) if e.get("name") == "Publish verdict"), None
    )
    assert verdict_analyse is not None
    script = verdict_analyse["run"]
    assert "ARTEFACT_OUTCOME" in verdict_analyse["env"], (
        "la jambe d'analyse doit savoir si la reprise est POSSIBLE"
    )
    assert "exit 1" in script, (
        "la reprise impossible (artefact non publie) reste un rouge : il n'y a "
        "rien a rejouer, la jambe ne peut pas rester verte"
    )
    assert "::warning" in script, (
        "quand la reprise est possible, la jambe d'analyse annonce la reprise "
        "au lieu de rougir"
    )
    # Le rouge du televersement MANQUANT doit etre porte par la jambe de
    # reprise, qui seule sait si le rejeu a reussi.
    branche_reprise = _branche(script, '${ARTEFACT_OUTCOME}" = "success"')
    assert "exit 1" not in branche_reprise, (
        "quand l'artefact est publie, la jambe d'analyse ne doit PAS rougir : "
        "le rouge du televersement vit dans la jambe de reprise"
    )
    assert "exit 0" in branche_reprise, (
        "la branche « reprise possible » doit rendre la jambe verte : le "
        "verdict final appartient a la jambe de reprise"
    )
    verdict_reprise = next(
        (e for e in _etapes(JOB_REPRISE) if e.get("name") == "Publish verdict"), None
    )
    assert verdict_reprise is not None
    assert "exit 1" in verdict_reprise["run"], (
        "la jambe de reprise doit rougir quand le rejeu echoue : c'est elle "
        "qui porte le rouge final"
    )
    assert "gh run rerun" in verdict_reprise["run"], (
        "le rouge doit nommer la commande de rejeu de la jambe"
    )


def test_la_reprise_attend_le_reset_par_l_organe_sans_dry_run():
    """La reprise precede un vrai televersement : elle peut, elle, attendre.

    L'attente se decide dans l'organe teste, pas en dur ; la borne est
    lisible dans le YAML.
    """
    attente = next(
        (
            e
            for e in _etapes(JOB_REPRISE)
            if e.get("name") == "Wait for the announced quota reset before the replay"
        ),
        None,
    )
    assert attente is not None, (
        "la reprise doit attendre le reset annonce avant de rejouer, sinon "
        "elle frappe un seau encore vide"
    )
    commande = attente["run"]
    assert "scripts/ci/wait_quota_reset.py" in commande
    assert "--dry-run" not in commande, (
        "c'est la jambe de reprise qui precede le televersement : le "
        "`--dry-run` de la jambe d'analyse y laisserait un quota vide"
    )
    assert "--cap-seconds" in commande, (
        "la borne d'attente doit etre lisible dans le YAML"
    )
    assert "sleep" not in commande.replace("sleep_", ""), (
        "la duree se decide dans l'organe teste, jamais en dur ici"
    )


def test_le_plafond_du_job_depasse_la_borne_d_attente():
    """Un `timeout-minutes` plus court que l'attente tue la jambe au moment
    ou elle attend -- le symptome (un job annule sans raison) ne dit rien de
    la cause. La borne se lit dans le YAML, la marge dans l'organe."""
    import importlib.util
    import sys

    chemin_organe = RACINE / "scripts" / "ci" / "wait_quota_reset.py"
    spec = importlib.util.spec_from_file_location("wait_quota_reset_borne", chemin_organe)
    organe = importlib.util.module_from_spec(spec)
    assert spec.loader
    # Le module doit etre dans `sys.modules` AVANT l'execution : le decorateur
    # `@dataclass` y cherche son propre module.
    sys.modules[spec.name] = organe
    spec.loader.exec_module(organe)

    jobs = _jobs()
    plafond = jobs[JOB_REPRISE].get("timeout-minutes")
    assert isinstance(plafond, int), (
        "le job de reprise doit avoir un plafond explicite : l'attente du "
        "reset est bornee par le YAML, pas par le defaut de l'action"
    )
    attente = next(
        (
            e
            for e in _etapes(JOB_REPRISE)
            if e.get("name") == "Wait for the announced quota reset before the replay"
        ),
        None,
    )
    assert attente is not None
    trouve = re.search(r"--cap-seconds\s+([0-9.]+)", attente["run"])
    assert trouve, "la borne d'attente doit etre lisible dans le YAML"
    borne = float(trouve.group(1))
    attente_max = borne + float(organe.MARGE_DEFAUT)
    assert plafond * 60 > attente_max, (
        f"le plafond du job ({plafond} min) doit depasser l'attente maximale "
        f"({attente_max:.0f} s) : sinon le job est tue par son propre plafond "
        "au moment ou il attend"
    )


def test_la_reprise_rejoue_le_meme_jeu_d_alertes():
    """Une `category` distincte creerait un SECOND jeu d'alertes pour la meme
    tete -- refuse par GitHub, et sans valeur."""
    premiere = _etape("upload", JOB_ANALYSE)
    seconde = _etape("upload", JOB_REPRISE)
    assert premiere["with"]["category"] == seconde["with"]["category"], (
        "la reprise rejoue le meme jeu d'alertes de tete"
    )


def test_le_sarif_rejoue_est_isole_du_marqueur_d_etat():
    """Le SARIF rejoue ne doit pas contenir le marqueur d'etat : l'action
    filtre les `*.sarif`, mais un marqueur au meme niveau rendrait la
    destination ambigue."""
    premiere = _etape("upload", JOB_ANALYSE)
    seconde = _etape("upload", JOB_REPRISE)
    assert premiere["with"]["sarif_file"] != seconde["with"]["sarif_file"], (
        "la reprise televerse le SARIF RECU par artefact, pas le repertoire "
        "de production de la jambe d'analyse"
    )
    assert "reprise" in seconde["with"]["sarif_file"], (
        "le SARIF rejoue doit venir du repertoire de reprise"
    )


def _motif_extraction_reset() -> str:
    """Le prefixe de ligne que la commande shippee du workflow extrait.

    La commande du workflow est de la forme `sed -n 's/<prefixe>//p'` : le
    motif doit etre un prefixe litteral. Une forme plus riche ferait echouer
    ce temoin, qui doit alors etre mis a jour -- c'est voulu : le temoin
    verrouille la forme SHIPPEE, pas une copie de celle-ci.
    """
    commande = _etape("attente")["run"]
    motifs = re.findall(r"s/([^/'\n]+)//p", commande)
    retenus = [m for m in motifs if "reset_at" in m]
    assert len(retenus) == 1, (
        f"le workflow doit extraire `reset_at` par une seule commande ; "
        f"trouve : {motifs}"
    )
    motif = retenus[0]
    assert re.fullmatch(r"\^[A-Za-z0-9_=]+", motif), (
        f"le motif shippe `{motif}` n'est pas un prefixe litteral : ce temoin "
        "ne sait l'appliquer que sous cette forme"
    )
    return motif[1:]


def _appliquer_prefixe(sortie: str, prefixe: str) -> str:
    """Ce que fait `sed -n 's/<prefixe>//p'` sur une sortie donnee.

    Une seule ligne retenue : le workflow prend la DERNIERE occurrence
    (`| tail -n1`), et l'organe ne sort qu'une ligne de cette cle.
    """
    trouvees = [
        ligne[len(prefixe):] for ligne in sortie.splitlines() if ligne.startswith(prefixe)
    ]
    return trouvees[-1] if trouvees else ""


def test_le_reset_annonce_est_reellement_extrait_par_la_commande_du_workflow(
    tmp_path,
):
    """L'extraction shippee rend l'heure du reset annonce.

    Temoin de la tranche 1 de #30383 (PR #33118), PRESERVE ici : un temoin
    qui ne fait pas tourner la chaine qu'il surveille ne prouve rien. C'est
    lui qui tombe quand l'organe cesse d'honorer son contrat « une cle par
    ligne » : le mutant (revenir a la seule ligne de resume) le fait echouer
    sur une valeur vide.

    Il porte aussi sur la jambe d'analyse, dont l'attente precede la reprise
    : la mesure du reset doit y etre lisible par la meme extraction.
    """
    prefixe = _motif_extraction_reset()
    reset = 1796000000
    fixture = tmp_path / "rate_limit.json"
    fixture.write_text(
        json.dumps(
            {
                "resources": {
                    "core": {
                        "limit": 5000,
                        "used": 5000,
                        "remaining": 0,
                        "reset": reset,
                    }
                }
            }
        ),
        encoding="utf-8",
    )
    proc = subprocess.run(
        [sys.executable, str(ORGANE), "--from-json", str(fixture), "--dry-run"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=True,
    )
    attendu = datetime.fromtimestamp(reset, tz=timezone.utc).strftime(
        "%Y-%m-%dT%H:%M:%SZ"
    )
    extrait = _appliquer_prefixe(proc.stdout, prefixe)
    assert extrait == attendu, (
        "l'extraction shippee du workflow doit rendre l'heure du reset : "
        f"attendu `{attendu}`, obtenu `{extrait}`. Sortie de l'organe :\n"
        f"{proc.stdout}"
    )


def test_le_verdict_nomme_l_heure_de_reprise_quand_il_n_a_pas_attendu():
    """Mesure du 04/12 sur #30395 : reset annonce dans 1037 s, borne 900 s,
    donc `retente=0` -- correct, mais le rouge ne disait pas quand rejouer.
    Six jambes `PR gate` ont ete rejouees a l'aveugle le meme jour."""
    attente = _etape("attente")
    assert "reset_at" in attente["run"], (
        "l'organe imprime `reset_at=` ; l'attente doit le transmettre"
    )
    verdict = next(
        (e for e in _etapes(JOB_ANALYSE) if e.get("name") == "Publish verdict"), None
    )
    assert verdict is not None
    assert "RESET" in verdict["env"]
    assert "reset annonce" in verdict["run"], (
        "le verdict doit nommer l'heure de reprise, pas seulement `retente=0`"
    )


# --- le contrat entre l'organe et le workflow -------------------------------
#
# Temoin de BOUT EN BOUT : la sortie reelle de l'organe, extraite par la
# commande reelle du workflow.
#
# Pourquoi ce temoin existe (defaut du 2026-12-20) : les deux temoins qui
# veillaient la-dessus passaient tous les deux sans voir le defaut. L'un
# verifiait que la chaine `reset_at` etait presente dans la commande du
# workflow, l'autre que la decision portait `quota=EPUISE`. Aucun n'executait
# l'extraction -- et l'extraction ne rendait RIEN : `reset_at=` etait une cle
# embarquee dans la ligne de resume `quota=...`, jamais une ligne a part
# entiere, donc `sed -n 's/^reset_at=//p'` ne trouvait aucune ligne. Le
# verdict rouge annoncait alors « reset non annonce » alors que l'heure etait
# connue, et six jambes `PR gate` avaient ete rejouees a l'aveugle le
# meme jour (mesure du 04/12). Un temoin qui ne fait pas tourner la chaine
# qu'il surveille ne prouve rien : il faut le mutant.


def _motif_extraction_reset() -> str:
    """Le prefixe de ligne que la commande shippee du workflow extrait.

    La commande du workflow est de la forme `sed -n 's/<prefixe>//p'` : le
    motif doit etre un prefixe litteral. Une forme plus riche ferait echouer
    ce temoin, qui doit alors etre mis a jour -- c'est voulu : le temoin
    verrouille la forme SHIPPEE, pas une copie de celle-ci.
    """
    commande = _etape("attente")["run"]
    motifs = re.findall(r"s/([^/'\n]+)//p", commande)
    retenus = [m for m in motifs if "reset_at" in m]
    assert len(retenus) == 1, (
        f"le workflow doit extraire `reset_at` par une seule commande ; "
        f"trouve : {motifs}"
    )
    motif = retenus[0]
    assert re.fullmatch(r"\^[A-Za-z0-9_=]+", motif), (
        f"le motif shippe `{motif}` n'est pas un prefixe litteral : ce temoin "
        "ne sait l'appliquer que sous cette forme"
    )
    return motif[1:]


def _appliquer_prefixe(sortie: str, prefixe: str) -> str:
    """Ce que fait `sed -n 's/<prefixe>//p'` sur une sortie donnee.

    Une seule ligne retenue : le workflow prend la DERNIERE occurrence
    (`| tail -n1`), et l'organe ne sort qu'une ligne de cette cle.
    """
    trouvees = [
        ligne[len(prefixe):] for ligne in sortie.splitlines() if ligne.startswith(prefixe)
    ]
    return trouvees[-1] if trouvees else ""


def test_le_reset_annonce_est_reellement_extrait_par_la_commande_du_workflow(
    tmp_path,
):
    """L'extraction shippee rend l'heure du reset annonce.

    C'est le temoin qui tombe quand l'organe cesse d'honorer son contrat
    « une cle par ligne » : le mutant (revenir a la seule ligne de resume)
    le fait echouer sur une valeur vide.
    """
    prefixe = _motif_extraction_reset()
    reset = 1796000000
    fixture = tmp_path / "rate_limit.json"
    fixture.write_text(
        json.dumps(
            {
                "resources": {
                    "core": {
                        "limit": 5000,
                        "used": 5000,
                        "remaining": 0,
                        "reset": reset,
                    }
                }
            }
        ),
        encoding="utf-8",
    )
    proc = subprocess.run(
        [sys.executable, str(ORGANE), "--from-json", str(fixture), "--dry-run"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=True,
    )
    attendu = datetime.fromtimestamp(reset, tz=timezone.utc).strftime(
        "%Y-%m-%dT%H:%M:%SZ"
    )
    extrait = _appliquer_prefixe(proc.stdout, prefixe)
    assert extrait == attendu, (
        "l'extraction shippee du workflow doit rendre l'heure du reset : "
        f"attendu `{attendu}`, obtenu `{extrait}`. Sortie de l'organe :\n"
        f"{proc.stdout}"
    )
