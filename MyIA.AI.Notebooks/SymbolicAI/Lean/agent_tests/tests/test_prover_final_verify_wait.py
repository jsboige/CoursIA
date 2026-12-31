"""#35514 point 3 : le final verify attend la file (bornee), puis compte
« non mesure » si l'organe refuse encore.

Les helpers sont extraits par AST depuis prover/provers.py (meme geste que
test_prover_organ_refused.py) : aucune pile LLM n'est importee.
"""
import ast
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from prover.verdicts import derive_result_kind  # noqa: E402


def _helpers():
    source = (ROOT / "prover" / "provers.py").read_text(encoding="utf-8")
    tree = ast.parse(source)
    noms = {"_organ_refusal_retryable", "_compile_final_verify"}
    body = [n for n in tree.body
            if isinstance(n, ast.FunctionDef) and n.name in noms]
    body += [n for n in tree.body
             if isinstance(n, ast.Assign)
             and any(isinstance(t, ast.Name) and t.id == "_FINAL_VERIFY_WAIT_CAP_S"
                     for t in n.targets)]
    module = ast.Module(body=body, type_ignores=[])
    env = {"__name__": "prover.provers", "__package__": "prover",
           "json": json, "time": time}
    exec(compile(module, source, "exec"), env)
    return env


class _Horloge:
    """Monotonic + sleep factices : le temps n'avance qu'aux sleeps."""

    def __init__(self):
        self.t = 0.0

    def monotonic(self):
        return self.t

    def sleep(self, secondes):
        self.t += secondes


class _Outils:
    """compile() qui rend une sequence de verdicts JSON, puis le dernier."""

    def __init__(self, verdicts):
        self._verdicts = list(verdicts)
        self.appels = 0

    def compile(self):
        self.appels += 1
        verdict = self._verdicts[min(self.appels - 1, len(self._verdicts) - 1)]
        return json.dumps(verdict)


_REFUS_CAP = {"organ_refused": True,
              "organ_refused_reason": "cap machine-wide 8: population native 8 + budget demande 2 > cap"}
_REFUS_EPINGLE = {"organ_refused": True,
                  "organ_refused_reason": "cache .lake/build present sans epingle connue : "
                                          "origine inconnue, l'auto-epinglage ne tranche pas"}
_REFUS_TELEMETRIE = {"organ_refused": True,
                     "organ_refused_reason": "telemetrie indisponible: commit (fail-closed)"}
_VERT = {"success": True, "sorry_count": 0}


def test_une_epingle_ou_la_telemetrie_ne_se_ressaiera_pas():
    env = _helpers()
    assert env["_organ_refusal_retryable"](_REFUS_EPINGLE["organ_refused_reason"]) is False
    assert env["_organ_refusal_retryable"](_REFUS_TELEMETRIE["organ_refused_reason"]) is False
    assert env["_organ_refusal_retryable"](_REFUS_CAP["organ_refused_reason"]) is True
    assert env["_organ_refusal_retryable"]("budget insuffisant (binding=ram)") is True


def test_un_refus_de_cap_est_ressaye_jusqua_l_admission():
    env = _helpers()
    horloge = _Horloge()
    outils = _Outils([_REFUS_CAP, _REFUS_CAP, _VERT])
    resultat = env["_compile_final_verify"](outils, deadline_s=600,
                                            sleep=horloge.sleep, monotonic=horloge.monotonic)
    assert resultat == _VERT and outils.appels == 3


def test_un_refus_non_retirable_est_rendu_immediatement():
    env = _helpers()
    horloge = _Horloge()
    outils = _Outils([_REFUS_EPINGLE, _VERT])
    resultat = env["_compile_final_verify"](outils, deadline_s=600,
                                            sleep=horloge.sleep, monotonic=horloge.monotonic)
    assert resultat == _REFUS_EPINGLE and outils.appels == 1


def test_la_borne_est_le_plus_petit_de_600_et_du_temps_restant():
    env = _helpers()
    horloge = _Horloge()
    outils = _Outils([_REFUS_CAP])  # refuse toujours
    env["_compile_final_verify"](outils, deadline_s=90,
                                 sleep=horloge.sleep, monotonic=horloge.monotonic)
    assert horloge.t <= 90 and outils.appels > 1
    horloge = _Horloge()
    outils = _Outils([_REFUS_CAP])
    env["_compile_final_verify"](outils, deadline_s=5000,
                                 sleep=horloge.sleep, monotonic=horloge.monotonic)
    assert horloge.t <= 600


def test_un_verdict_sans_refus_ne_ressaye_pas():
    env = _helpers()
    horloge = _Horloge()
    outils = _Outils([_VERT])
    assert env["_compile_final_verify"](outils, deadline_s=600,
                                        sleep=horloge.sleep,
                                        monotonic=horloge.monotonic) == _VERT
    assert outils.appels == 1


def test_un_premier_verdict_refuse_est_reutilise_sans_recompiler():
    env = _helpers()
    horloge = _Horloge()
    outils = _Outils([_VERT])
    resultat = env["_compile_final_verify"](outils, deadline_s=600, premier=_REFUS_CAP,
                                            sleep=horloge.sleep, monotonic=horloge.monotonic)
    assert resultat == _VERT and outils.appels == 1


def test_la_cle_lue_est_celle_emise_par_compile():
    """Les verdicts factices portent la clé que `TacticTools.compile()`
    émet réellement (`tools.py`), pas une orthographe voisine : la réserve
    de PR #35961 (la lecture d'une clé absente rendait tout refus
    retirable, attente jusqu'à 600 s)."""
    source = (ROOT / "prover" / "tools.py").read_text(encoding="utf-8")
    assert '"organ_refused_reason":' in source
    assert '"organ_refusal_reason":' not in source
    for refus in (_REFUS_CAP, _REFUS_EPINGLE, _REFUS_TELEMETRIE):
        assert "organ_refused_reason" in refus
        assert "organ_refusal_reason" not in refus


def test_le_kind_non_mesure_derive_du_drapeau_unmeasured():
    assert derive_result_kind({"unmeasured": True}, 1, 1) == "unmeasured"
    # Le progres reel prime : un run qui a baisse le sorry reste un harvest.
    assert derive_result_kind({"unmeasured": True}, 0, 1) == "sorry_decreased"
    # Sans le drapeau, le comportement historique est intact.
    assert derive_result_kind({}, 1, 1) == "no_progress"
