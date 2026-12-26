"""#26364 — une fermeture qui ne porte pas sur la reserve n'eteint rien.

La famille CLOSE-THE-LOOP (#12944) est un geste de FERMETURE d'une
RESERVE : « Mon concern (registre de 18 entrees...) est traite et ferme »,
« mon nit est clos ». Les marqueurs plats de cette famille (« est ferme »,
« est clos », « est resolu », « traite et ferme ») matchent en revanche
TOUT SUJET : « L'issue #19915 est fermee », « la porte est fermee » — la
fermeture d'une AUTRE chose n'est pas la levee d'une reserve. L'issue
fondatrice proposait elle-meme l'ancrage sur le sujet
(`\\b(concern|nit|reserve).+(est|ont).+(traite|clos|ferme|resolu)`) ; la
liste plate en a perdu l'ancrage.

Instances mesurees (corpus de 100 PRs ouvertes, 62 reviews) : PR #31841 et
PR #31821 — revue `clusterManager-Myia`, state COMMENTED, quatre points a
lever chacune. Avant le correctif, la fermeture d'une issue / d'une porte
eteignait la reserve et le merge-gate rendait VERT.

La garde lit la PHRASE qui porte la fermeture : si elle ne nomme aucune
reserve, la fermeture porte autre chose et n'eteint pas la reserve. La
phrase entiere est lue parce que le sujet peut etre eloigne du verbe.

Les controles doivent rester IDENTIQUES : le close-the-loop canonique de
#12944, les trois levees explicites acceptees par #18336, et les gestes
globaux (LGTM, « je merge »).
"""
import importlib.util
import sys
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check_unaddressed_nits.py"
spec = importlib.util.spec_from_file_location("check_unaddressed_nits", SCRIPT)
mod = importlib.util.module_from_spec(spec)
sys.modules["check_unaddressed_nits"] = mod
spec.loader.exec_module(mod)

BOT = "clusterManager-Myia"


# --- Les deux instances mesurees : la fermeture porte autre chose ---

def test_fermeture_d_une_issue_n_eteint_pas_la_reserve():
    # Instance #31841 : « L'issue #19915 est fermee, et ce runner appartient
    # au pool que le watchdog donnait comme epargne. » La fermeture porte
    # sur l'ISSUE, pas sur la reserve.
    body = ("**VERDICT: CONCERNS** — deux points a lever.\n\n"
            "L'issue #19915 est fermee, et ce runner appartient au pool que "
            "le watchdog donnait comme epargne.")
    assert mod.classify(BOT, body) == "BOT-CONCERN"


def test_fermeture_d_une_porte_n_eteint_pas_la_reserve():
    # Instance #31821 : « CI rouge a la tete, non imputable au diff, mais la
    # porte est fermee. » La fermeture porte sur la PORTE (le gate), pas sur
    # la reserve.
    body = ("**VERDICT: CONCERNS** — deux points a lever.\n\n"
            "**CI rouge a la tete, non imputable au diff, mais la porte est "
            "fermee.**")
    assert mod.classify(BOT, body) == "BOT-CONCERN"


# --- Le LABEL de verdict n'est pas un sujet ---

def test_verdict_en_phrase_courte_n_eteint_pas_la_reserve():
    # « VERDICT: CONCERNS » nomme le verdict emis, pas l'objet de la
    # fermeture : la garde ne doit pas le lire comme un sujet de reserve.
    body = "**VERDICT: CONCERNS** — la porte est fermee."
    assert mod.classify(BOT, body) == "BOT-CONCERN"


def test_sujet_dans_une_autre_phrase_n_eteint_pas_la_reserve():
    # Le sujet d'une AUTRE phrase ne vaut pas sujet de la fermeture : le
    # reserve est traitee, mais c'est la PORTE qui est fermee.
    body = ("**VERDICT: CONCERNS** — Mon concern est traite au commit "
            "abc1234.\n\nLa porte est fermee.")
    assert mod.classify(BOT, body) == "BOT-CONCERN"


# --- Controle : le close-the-loop canonique (#12944) reste une levee ---

def test_close_the_loop_canonique_eteint_la_reserve():
    body = ("[Hermes] — close-the-loop sur ma review REQUEST_CHANGES de "
            "#12900. Mon **concern** (registre de 18 entrees) est **traite "
            "et ferme**.")
    assert mod.classify(BOT, body) is None


# --- Controle : les trois levees explicites acceptees par #18336 ---

def test_reserve_levee_eteint_la_reserve():
    body = ("**VERDICT: CONCERNS** — point de precision. Reserve levee : "
            "corrige au commit abc1234.")
    assert mod.classify(BOT, body) is None


def test_la_reserve_est_levee_eteint_la_reserve():
    body = ("**VERDICT: CONCERNS** — point mineur. La reserve est levee au "
            "commit abc1234.")
    assert mod.classify(BOT, body) is None


def test_les_reserves_sont_levees_eteintent_la_reserve():
    body = ("**VERDICT: CONCERNS** — points mineurs. Les deux reserves sont "
            "levees au commit abc1234.")
    assert mod.classify(BOT, body) is None


# --- Controle : le sujet « point » / « nit » tient la meme place ---

def test_mon_point_est_clos_eteint_la_reserve():
    body = "**VERDICT: CONCERNS** — mon point est clos au commit abc1234."
    assert mod.classify(BOT, body) is None


def test_mon_nit_est_clos_eteint_la_reserve():
    body = "**VERDICT: CONCERNS** — mon nit est clos au commit abc1234."
    assert mod.classify(BOT, body) is None


# --- Controle : les gestes globaux ne sont pas de la famille fermeture ---

def test_lgtm_global_eteint_la_reserve():
    body = "**VERDICT: CONCERNS** — un point. LGTM apres correction, je merge."
    assert mod.classify(BOT, body) is None


# --- Le garde-fou : la fermeture d'un AUTRE objet reste une levee sans
#     reserve a proteger (rien a eteint, rien ne se passe) ---

def test_sans_reserve_la_fermeture_ne_eteint_rien():
    # Aucun marqueur de reserve dans le corps : le classement reste None,
    # mais pour la bonne raison (aucune reserve), pas grace a la levee.
    body = "La porte est fermee."
    assert mod.classify(BOT, body) is None
