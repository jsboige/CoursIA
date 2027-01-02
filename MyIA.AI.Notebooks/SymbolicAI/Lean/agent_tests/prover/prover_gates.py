"""Portes de decision du prover Lean : la couche pure, testee sans la pile LLM.

Ce module porte la COUCHE DE DECISION des portes que les deux prove_sorry
appellent (le multi-agent et l'autonome) :

* le succes autonome (_autonomous_success_gate) ;
* la mutation d'enonce (_stmt_mutation_guard) ;
* la baseline de garde FX-6 (_guard_baseline_sorry_count) ;
* le faux negatif de verification finale (_final_verify_is_false_negative) ;
* l'echeance qui garde une preuve verrouillee (_deadline_keeps_latched_proof) ;
* le verdict de preuve re-derive de l'organe, jamais du message d'agent
  (_proof_verdict_from_organ) ;
* l'arret du flot multi-agent a zero sorry (zero_sorry_reached, passe 36) ;
* le triage a trois etats de la re-verification (_ReverifyUnknown,
  decide_reverify_leg, reverify_leg_verdict) ;
* les refus de tete : sorry honnete, sorry en enonce, corps de definition,
  but trivial True, cible documentee intricable.

Pourquoi un module a part : ces portes etaient meleees a l'organe
prover/provers.py, qui importe agent_framework et agent_framework_openai a
son sommet. Sur un runner CI nu la pile LLM est absente : tout test qui
importait prover.provers etait SAUTE a la collecte, et les portes -- le code
qui decide si une session est un succes, un echec honnete ou une fausse
reussite -- n'etaient donc jamais exercees la ou elles sont le plus
fragiles. Ici le module s'importe sans la pile : les tests de portes
s'executent partout, y compris sur un runner nu.

Le contrat de purete, verifie par un test sur l'arbre syntaxique de ce
module : AUCUN sous-processus, AUCUNE connexion reseau, AUCUNE horloge,
AUCUNE ecriture sur stdout. Les seuls acces au disque sont des LECTURES de
chemins explicites (le fichier de preuve pour l'echeance verrouillee) ; la
lecture fait partie de l'observation, pas de la decision. Les impressions
restent dans l'organe : ce module renvoie un verdict, l'organe l'affiche.

Ce module ne change aucun verdict : il deplace la decision. La coquille
d'orchestration (lecture, impression, ecriture disque, appel du compilateur)
reste dans provers.py.

Precedents : prover/p4_final_verify.py (#29311, portes FX-13) et
prover/forensic_guards.py (#6790 / #6907), memes principes.
"""

from __future__ import annotations

from pathlib import Path
from typing import Optional


# ---------------------------------------------------------------------------
# Le succes autonome
# ---------------------------------------------------------------------------


def _autonomous_success_gate(final_sorry: int, original_sorry_count: int,
                             final_build_ok: bool,
                             verified_tactic_count: Optional[int] = None,
                             structurally_proved: bool = False
                             ) -> tuple[bool, bool]:
    """Decide du succes d'une session autonome a partir des comptes de fin.

    Decision pure derriere la porte du cas d'augmentation (#1483). Un fichier
    qui COMPILIE (final_build_ok) est un succes quand le compte de sorry a
    BAISSE, ou quand il s'est maintenu / a AUGMENTE par une decomposition
    strategique (progression structurelle) tout en restant au-dessus de zero.
    Un echec de compilation n'est jamais un succes. Le cas d'augmentation est
    precisement la cible de P4 : une decomposition qui augmente le compte de
    sorry mais compile sans erreur doit rapporter un succes et ne doit PAS
    etre annulee -- la branche d'annulation en amont est declenchee par
    final_build_ok (level_1_build) seule, donc une augmentation du compte
    n'y atteint jamais tant que la compilation passe.

    FX-6 (#1453, incident Reidemeister 2026-07-02) : quand
    verified_tactic_count est fourni, une BAISSE du compte de sorry
    accompagnee de ZERO tactic verifiee par la compilation n'est PAS un
    succes. Une baisse que personne n'a prouvee signifie que l'enonce
    lui-meme a ete mute (par exemple un trou en enonce
    « sorry -- ambient_isotopic k1 k2 » reecrit en « KnotEquiv k1 k2 », ce qui
    transforme le theoreme en X <-> X vacu et ferme par « Iff.rfl ») : le
    fichier compile, le compte baisse, et rien n'a ete prouve. None conserve
    le comportement d'avant FX-6 pour les appelants historiques.

    FX-13 (#24581) : structurally_proved est la seule exception a cette
    lecture -- la porte de l'appelant a etabli que des editions structurelles
    verifiees par la compilation ont produit la baisse et que la cible est la
    meme enonce, sans axiome (_structural_proof_verdict). C'est une baisse,
    donc elle ne compte que sous le compte de depart de la session, et elle
    exige toujours la compilation.

    FX-8 (#1453, NanoClaw #4936) : le membre « progression structurelle »
    avait le meme trou -- « final >= original » couvre le cas d'egalite d'une
    restauration apres mutation d'enonce (« final == original » apres
    annulation, zero tactic verifiee), donc une mutation restauree
    rapporterait structural_progress = True. Un resultat au meme compte
    n'est plus une progression structurelle que si au moins une tactic est
    verifiee par la compilation ; une decomposition (« final > original ») et
    le cas historique « verified is None » ne sont pas touches. Cela ferme
    l'asymetrie du chemin autonome de #4909 (le chemin multi-agent force
    structural_progress = False apres sa garde de mutation ; le chemin
    autonome delegue ici).

    Renvoie le couple (success, structural_progress).
    """
    structural_progress = (
        final_sorry >= original_sorry_count
        and final_build_ok
        and final_sorry > 0
        # FX-8 (#1453, NanoClaw #4936) : un resultat au meme compte et compile
        # (« final == original ») n'est une « progression structurelle » que si
        # au moins une tactic est verifiee par la compilation. Sinon c'est une
        # restauration apres mutation d'enonce (le chemin autonome revient au
        # fichier d'origine apres le declenchement de _stmt_mutation_guard,
        # d'ou « final == original ET verified == 0 ») ou une absence
        # d'action -- ni l'un ni l'autre n'est une vraie preuve restructured.
        # Les cas legitimes sont preserves : une decomposition
        # (« final > original », compte verifie quelconque) et une
        # restructuration historique au meme compte (« verified is None »)
        # restent une progression structurelle. Cela reflete la garde
        # FX-6 du sorry_drop et ferme l'asymetrie du chemin autonome de #4909
        # (le chemin multi-agent force structural_progress = False apres la
        # garde de mutation ; le chemin autonome delegue ici).
        and not (verified_tactic_count == 0
                 and final_sorry == original_sorry_count)
    )
    sorry_drop = final_sorry < original_sorry_count
    if verified_tactic_count is not None and verified_tactic_count == 0:
        sorry_drop = False
    # FX-13 (#24581) : une preuve structurelle est une baisse produite par des
    # editions de fichier verifiees par la compilation plutot que par une
    # tactic. La porte de l'appelant s'en porte garante (enonce et prefixe
    # textuellement intacts, pas d'axiome sorryAx) ; la condition de baisse
    # est reecrite ici pour que le drapeau ne puisse pas passer seul.
    structural_drop = structurally_proved and final_sorry < original_sorry_count
    success = (
        (sorry_drop or structural_progress or structural_drop)
        and final_build_ok
    )
    return success, structural_progress


# ---------------------------------------------------------------------------
# La mutation d'enonce et la baseline de garde
# ---------------------------------------------------------------------------


def _stmt_mutation_guard(final_sorry: int, original_sorry_count: int,
                         final_build_ok: bool, proof_found: bool,
                         verified_tactic_count: int) -> bool:
    """FX-6 (#1453) : detecte une fausse reussite par mutation d'enonce.

    Incident fondateur (Reidemeister.lean L545, 2026-07-02, trace
    multi_custom_Reidemeister_L545_openrouter_result.json) : l'agent a
    remplace le trou en enonce « sorry -- ambient_isotopic k1 k2 » par le
    membre de droite « KnotEquiv k1 k2 », produisant un theoreme vacu
    X <-> X ferme par « Iff.rfl ». La session a persiste avec success=True
    alors que le JSON de resultat montrait « proof=null ET attempts=0 ET
    sorry_delta=-2 » : les membres « baisse » de la porte de succes n'etaient
    conditionnes a AUCUNE tactic verifiee.

    Une baisse du compte de sorry qu'aucune tactic verifiee par la compilation
    n'a produite est une mutation de l'enonce, pas une preuve. L'appelant doit
    restaurer le contenu d'origine du fichier et signaler le resultat
    STMT_MUTATION_FALSE_SUCCESS.

    #17433 : original_sorry_count est ici la BASELINE de la garde -- les
    appelants doivent passer le compte COMMITTE (voir
    _guard_baseline_sorry_count), jamais le compte de session posterieur au
    calage, sinon le verdict acquiert la double semantique de calibration
    documentee la-bas.
    """
    return (
        final_build_ok
        and final_sorry < original_sorry_count
        and not proof_found
        and verified_tactic_count == 0
    )


def _guard_baseline_sorry_count(demo: dict, original_sorry_count: int) -> int:
    """#17433 : la baseline FX-6 doit etre le compte de sorry COMMITTE.

    Sur le chemin de calibration #1453, le lanceur cale la preuve approuvee
    (0 -> 1 sorry) AVANT que prove_sorry ne lise le fichier : un
    original_sorry_count naif decrit donc le fichier CALE. Mesurer FX-6
    contre le calage donne a STMT_MUTATION_FALSE_SUCCESS une double
    semantique (#17433, barreaux 39-41 du gradient #17409) : (1) la capture
    voulue -- une baisse de sorry sans tactic verifiee ; (2) un recouvrement
    non documente -- sur une session de calibration, « l'agent a reproduit la
    preuve commitee » et « le fichier est simplement au niveau du calage »
    se lisent tous deux comme une baisse par rapport au calage, et le message
    de la garde ne sait pas les distinguer. Mesurer sur le compte commite (le
    lanceur le met de cote sur le dict de demo, avant le calage) garde le
    verdict sensibe : descendre SOUS le compte commite est une vraie mutation
    d'un theoremme a l'autre ; ne lever que le calage injecte ne l'est pas (la
    porte de succes et la restauration finale du lanceur s'en chargent).
    """
    pre_stub = demo.get("pre_stub_sorry_count")
    return int(pre_stub) if pre_stub is not None else original_sorry_count


# ---------------------------------------------------------------------------
# Le faux negatif de verification finale
# ---------------------------------------------------------------------------


def _final_verify_is_false_negative(final_verify: dict) -> bool:
    """Bug 1b (#6790 forensic) : detecte un faux negatif incoherent.

    Incident fondateur (DEMO 62, conway_lean L2892, 2026-07-16, trace
    ai01_demo62_wt2_1784170024.log) : la verification finale obligatoire a
    rapporte level_1_build=False avec errors=[] (zero erreur de compilation)
    sur un instantane dont l'outil build_check etait passe environ 20 minutes
    plus tot sur le contenu EXACTEMENT identique. Le retour en arriere
    aveugle, au point de verification, a detruit une vraie decomposition en
    cinq sous-but (progression structurelle perdue, exhumee seulement par
    extraction manuelle du passage).

    Cause racine : level_1_build derive de verifier.success (voir
    tools.py::compile), dont l'analyse est sensible au prefixe
    « warning: manifest out of date » de l'arbre de travail et a l'etat du
    cache -- alors que error_count est analyse par expression rationnelle
    directement depuis la sortie brute du lac. Quand les deux divergent sur
    zero erreur, AUCUNE erreur de compilation n'existe dans la sortie : la
    compilation est reellement passee ; le level_1_build=False est le
    faux negatif.

    Un echec de compilation reel produit toujours au moins une erreur
    analysable (expression rationnelle de tools.py), donc cette garde ne
    masque jamais une vraie casse. Le dict de verification synthetise sur un
    crash (errors=[{"message": "final-verify crashed: ..."}], sans
    error_count) donne err_count=1 -> pas un faux negatif -> l'annulation
    reste, ce qui preserve le comportement prudent anterieur.
    """
    if final_verify.get("organ_refused"):
        return False
    if final_verify.get("level_1_build", False):
        return False  # la compilation a reussi -- pas un faux negatif
    err_count = final_verify.get("error_count")
    if err_count is None:
        err_count = len(final_verify.get("errors", []))
    return err_count == 0


# ---------------------------------------------------------------------------
# L'echeance qui garde une preuve verrouillee
# ---------------------------------------------------------------------------


def _deadline_keeps_latched_proof(tactic_tools) -> bool:
    """#24469 : a une annulation sur echeance de raisonnement, garder une
    preuve deja verrouillee.

    VerifyExecutor ne verrouille tactic_tools.proof_latched qu'apres que
    verify_sorry_replacement a reussi avec persist_on_success (reconstruction
    reelle du module) ou que le verrouillage sur place a confirme une
    compilation. La porte de succes exige toujours final_build_ok de la
    verification finale obligatoire, et la garde de mutation d'enonce
    s'execute toujours : le verrou ne peut pas transformer une edition non
    verifiee en succes, il empeche seulement l'echeance d'effacer une vraie
    reussite.

    #24545 : le verrou ne decide plus rien seul -- il DECIDE. Une session peut
    prouver le sorry A puis travailler sur le sorry B (la ligne cible est
    figee au debut de la session et jamais mise a jour -- workflow.py:1216),
    donc un booleen brut rapportait « preuve trouvee » pour un sorry toujours
    sorry sur le disque. La decision se prend maintenant contre le FICHIER :

      * le verrou doit nommer le sorry qu'il a prouve
        (proof_latched_for_line) ;
      * cette ligne ne doit plus porter de sorry sur le disque MAINTENANT
        (la preuve a survecu) ;
      * le compte de sorry reels sur le disque doit etre strictement inferieur
        au compte de depart de la session -- le meme oracle que le verrou sur
        place (workflow.py:1249), qui distingue « un sorry a ete prouve » de
        « les lignes ont seulement bouge ».

    Un verrou qui echoue a l'une de ces conditions est abandonne : l'echeance
    rapporte alors le resultat honnete (la session n'a pas prouve le sorry
    sur lequel elle travaillait).
    """
    if not bool(getattr(tactic_tools, "proof_latched", False)):
        return False

    latched_line = getattr(tactic_tools, "proof_latched_for_line", None)
    if latched_line is None:
        # Un verrou sans cible ne peut pas etre verifie contre le fichier. On
        # l'abandonne plutot que rapporter une preuve que l'on ne sait pas
        # localiser.
        return False

    filepath = getattr(tactic_tools, "_filepath", None)
    if not filepath:
        return False

    try:
        from pathlib import Path as _LatchPath
        from .lean_utils import count_real_sorries as _count_real_sorries
        current = _LatchPath(filepath).read_text(encoding="utf-8")
    except Exception:
        # Le fichier est illisible : on ne peut pas confirmer que la preuve a
        # survecu, donc le verrou ne peut pas etre honore. On rapporte le
        # resultat honnete.
        return False

    lines = current.split("\n")
    line = int(latched_line)
    if not (1 <= line <= len(lines)) or "sorry" in lines[line - 1]:
        # Le sorry verrouille est de retour sur le disque (ou la ligne n'existe
        # plus) : la preuve n'a pas survecu.
        return False

    # La ligne verrouillee est degagee. Cela n'est une preuve que si le
    # COMPTE de sorry a baisse sous la baseline de session -- sinon les lignes
    # ont seulement bouge (un sorry a ete reecrit ailleurs, compte inchange).
    baseline = getattr(tactic_tools, "_original_sorry_count", None)
    if baseline is None or baseline <= 0:
        return False
    try:
        if _count_real_sorries(current) >= int(baseline):
            return False
    except Exception:
        return False

    return True


# ---------------------------------------------------------------------------
# T3 (#29828) : le verdict de preuve appartient a l'organe
# ---------------------------------------------------------------------------

PROOF_REFUSAL_CLAIM_WITHOUT_DISK_EVIDENCE = "claim_without_disk_evidence"


def _proof_verdict_from_organ(agent_flow_claim: bool,
                              tactic_tools) -> tuple[bool, str]:
    """T3 (#29828) : re-deriver le verdict de preuve depuis l'organe.

    Le message qui circule entre agents porte un booleen ``proof_found`` ;
    l'ancien appelant le lisait tel quel (``getattr(final_msg, ...)``). Un
    champ du flot d'agents n'est pas une preuve : seule la verification de
    l'organe -- le verrou, lie a la ligne qu'il a prouvee, reconfronte au
    fichier livre -- decide.

    Retourne ``(proof_found, refusal)``. ``refusal`` est vide quand le flot
    et l'organe s'accordent, ou quand le flot ne revendique rien. Il vaut
    ``claim_without_disk_evidence`` quand le flot revendique une preuve que
    l'organe ne confirme pas : la revendication ne devient alors jamais un
    succes, la session reste ``no_progress``.

    Un verrou valide est honore meme quand le message ne le revendique pas :
    le flot d'agents peut perdre le booleen en changeant d'emetteur, le
    fichier non.
    """
    organ_proof = _deadline_keeps_latched_proof(tactic_tools)
    if agent_flow_claim and not organ_proof:
        return False, PROOF_REFUSAL_CLAIM_WITHOUT_DISK_EVIDENCE
    return organ_proof, ""


# ---------------------------------------------------------------------------
# Passe 36 (#1453) : l'arret a zero sorry du flot multi-agent
# ---------------------------------------------------------------------------


def zero_sorry_reached(tactic_tools, state) -> bool:
    """Passe 36 (#1453) : une compilation de la session a-t-elle deja rendu
    zero sorry ?

    Un seul verrou, deux lectures : ``TacticTools._zero_sorry_reached`` (pose
    par ``_record_sorry_count``, site unique de capture de ``compile()`` et
    des controles de compilation des editions) et son miroir sur l'etat
    partage, ``ProofState.zero_sorry_reached``. Lecture par ``getattr`` : le
    noeud de verification du flot est construit avec ou sans outils de
    tactic, et un objet absent n'est jamais une raison de tomber.

    Decision pure : le module dit si la condition est remplie, il n'arrete
    rien. L'orchestration (le noeud de verification, seule arete sortante du
    noeud Tactic) rend la main sur ce verdict, a l'entree du noeud, avant
    tout routage. Le verdict de la SESSION reste aux portes de fin de session
    (compilation finale, FX-13, integrite, axiomes) : l'arret termine la
    boucle, il ne prouve rien par lui-meme. Dans la trace de la passe 36
    (Panel.lean L88, 2026-12-27), le run a poursuivi quatre tours Tactic de
    plus sur un fichier deja complet, jusqu'au plafond delta0.
    """
    if bool(getattr(tactic_tools, "_zero_sorry_reached", False)):
        return True
    return bool(getattr(state, "zero_sorry_reached", False))


# ---------------------------------------------------------------------------
# Le triage a trois etats de la re-verification
# ---------------------------------------------------------------------------


class _ReverifyUnknown:
    """Etat INCONNU du triage de _reverify_compiles_clean (#18432).

    Porte par la re-verification fraiche quand la compilation a atteint son
    budget d'horloge : AUCUN verdict de compilation n'existe -- le contenu
    n'est ni confirme propre ni prouve casse. Distinct de False (erreurs
    reelles analysables, ou crash de la re-verification elle-meme -- les deux
    ferment vers l'annulation).

    La faussabilite est un contrat DUR : un site d'appel historique
    « if _reverify_compiles_clean(...) » ne doit JAMAIS preserver sur un
    INCONNU. Une valeur tri-etat de type chaine ou Enum serait vraie et
    retournerait silencieusement les issues inconnues du cote des issues
    preservees -- cette classe est fausse par construction, donc le mode de
    defaut d'un appelant non mis a jour est une annulation prudente, jamais
    une preservation non verifiee. Les appelants qui ont besoin du troisieme
    etat testent isinstance(rv, _ReverifyUnknown).
    """

    __slots__ = ("reason", "timeout_s", "detail")

    def __init__(self, reason: str, timeout_s=None, detail=None):
        self.reason = reason
        self.timeout_s = timeout_s
        # #35514 : la raison d'admission de l'organe (``organ_refused_reason``)
        # quand un refus l'a produite ; ``None`` quand elle n'a pas ete
        # capturee -- le message final le dit explicitement au lieu de la
        # perdre silencieusement.
        self.detail = detail

    def __bool__(self) -> bool:
        return False

    def __repr__(self) -> str:
        return (f"_ReverifyUnknown(reason={self.reason!r}, "
                f"timeout_s={self.timeout_s!r}, detail={self.detail!r})")


#: Jambe « la re-verification confirme : on preserve ».
REVERIFY_LEG_PRESERVE = "preserve"
#: Jambe « aucun verdict de compilation : on archive puis on restaure ».
REVERIFY_LEG_UNKNOWN = "unknown"
#: Jambe « la re-verification echoue : on restaure l'original ».
REVERIFY_LEG_REVERT = "revert"


def decide_reverify_leg(rv_state) -> str:
    """Classe l'etat de re-verification en jambe de decision.

    Compare l'etat EXPLICITEMENT (is True / isinstance), jamais par verite
    conditionnelle : un etat INCONNU ne doit jamais preserver.

    * True -> REVERIFY_LEG_PRESERVE (la compilation fraiche confirme que
      l'instantane compile) ;
    * _ReverifyUnknown -> REVERIFY_LEG_UNKNOWN (aucun verdict) ;
    * tout le reste (False, c'est-a-dire une erreur reelle analysable ou un
      crash de la re-verification) -> REVERIFY_LEG_REVERT.
    """
    if rv_state is True:
        return REVERIFY_LEG_PRESERVE
    if isinstance(rv_state, _ReverifyUnknown):
        return REVERIFY_LEG_UNKNOWN
    return REVERIFY_LEG_REVERT


def reverify_leg_verdict(leg: str, final_sorry: int,
                         original_sorry_count: int,
                         structural_progress: bool,
                         patch=None, restored: bool = True) -> dict:
    """Verdict de la jambe de re-verification, pur.

    Renvoie final_build_ok (Vrai seulement sur la jambe de preservation -- la
    porte de succes de l'appelant ne peut donc jamais s'allumer autrement),
    unknown, patch, restored, et le final_sorry / structural_progress
    recalcules pour les jambes non-preservees.

    Les deux champs qui dependent de l'archive (patch et restored) sont
    fournis par l'appelant : c'est le seul a faire de l'E/S. Ils ne sont
    significatifs que sur la jambe INCONNU ; les deux autres jambes ont un
    resultat d'archive impose (aucun patch, restauration faite).
    """
    if leg == REVERIFY_LEG_PRESERVE:
        return {"final_build_ok": True, "unknown": False, "patch": None,
                "restored": True, "final_sorry": final_sorry,
                "structural_progress": structural_progress}
    if leg == REVERIFY_LEG_UNKNOWN:
        return {"final_build_ok": False, "unknown": True, "patch": patch,
                "restored": restored, "final_sorry": original_sorry_count,
                "structural_progress": False}
    return {"final_build_ok": False, "unknown": False, "patch": None,
            "restored": True, "final_sorry": original_sorry_count,
            "structural_progress": False}


# ---------------------------------------------------------------------------
# Les refus de tete
# ---------------------------------------------------------------------------


def refusal_banner(message: str) -> str:
    """Encadre un message de refus (bandeau de 70 points d'exclamation).

    L'organe l'imprime tel quel ; le module ne fait aucune impression.
    """
    return f"\n{'!'*70}\n{message}\n{'!'*70}\n"


def decide_honest_sorry(static_hit: bool, static_reason: str,
                        is_honest: bool, comment_block: str,
                        filepath: str, sorry_line: int,
                        demo_name: str) -> Optional[dict]:
    """Verdict de la porte « sorry honnete », pur.

    Deux observations arrivent separement de l'orchestrateur : le registre
    statique HONEST_SORRIES (static_hit / static_reason) et le balayage
    dynamique des commentaires (is_honest / comment_block). Le registre
    statique l'emporte quand il designe la ligne -- c'est le repli documente
    du detecteur dynamique, qui ne lit que les commentaires situes au-dessus
    du sorry.

    Renvoie None quand la porte ne se declenche pas ; sinon un objet
    {"verdict": <dict de resultat>, "message": <texte affiche>}.
    """
    if static_hit:
        reason = static_reason
        message = (
            f"REFUSED: sorry at {filepath}:{sorry_line} is registered as HONEST "
            f"(intentionally unprovable). Reason: {reason}"
        )
        return {
            "verdict": {
                "success": False,
                "skipped": True,
                "reason": "honest_sorry_static",
                "detail": reason,
                "demo": demo_name,
                "sorry_line": sorry_line,
                "filepath": filepath,
            },
            "message": message,
        }
    if is_honest:
        message = (
            f"REFUSED: sorry at {filepath}:{sorry_line} is documented as HONEST. "
            f"Comment block immediately above:\n{comment_block}\n"
            "If this is wrong, edit the comment to remove the impossibility "
            "marker (FIXME / cannot be proved / counter-example / etc.)."
        )
        return {
            "verdict": {
                "success": False,
                "skipped": True,
                "reason": "honest_sorry_dynamic",
                "detail": comment_block,
                "demo": demo_name,
                "sorry_line": sorry_line,
                "filepath": filepath,
            },
            "message": message,
        }
    return None


def decide_in_statement_sorry(is_in_statement: bool, filepath: str,
                              sorry_line: int,
                              demo_name: str) -> Optional[dict]:
    """Verdict de la porte « sorry en enonce », pur.

    L'observation (is_in_statement) vient du balayage textuel de
    lean_utils.sorry_is_in_statement ; le module ne lit aucun fichier.

    Renvoie None quand la porte ne se declenche pas ; sinon un objet
    {"verdict": <dict de resultat>, "message": <texte affiche>}.
    """
    if not is_in_statement:
        return None
    message = (
        f"REFUSED: sorry at {filepath}:{sorry_line} is INSIDE the declaration "
        f"statement (before its ':='). Filling it is a specification "
        f"decision, not a proof — a human must decide what the statement "
        f"says. (FX-6b, founding incident Reidemeister.lean L545)"
    )
    return {
        "verdict": {
            "success": False,
            "skipped": True,
            "reason": "in_statement_sorry",
            "detail": message,
            "demo": demo_name,
            "sorry_line": sorry_line,
            "filepath": filepath,
        },
        "message": message,
    }


def decide_def_body_sorry(is_def_body: bool, filepath: str,
                          sorry_line: int, demo_name: str) -> Optional[dict]:
    """Verdict de la porte « corps de definition », pur.

    L'observation (is_def_body) vient du balayage textuel de
    lean_utils.sorry_is_def_body ; le module ne lit aucun fichier.

    Renvoie None quand la porte ne se declenche pas ; sinon un objet
    {"verdict": <dict de resultat>, "message": <texte affiche>}.
    """
    if not is_def_body:
        return None
    message = (
        f"REFUSED: sorry at {filepath}:{sorry_line} is the BODY of a "
        f"definition (def/abbrev/instance/structure/inductive/class, after "
        f"its ':='). Filling a definition body is a design decision, not a "
        f"proof — a human must decide what the object IS, not the prover. "
        f"(#12658; body-form mirror of FX-6b)"
    )
    return {
        "verdict": {
            "success": False,
            "skipped": True,
            "reason": "def_body_sorry",
            "detail": message,
            "demo": demo_name,
            "sorry_line": sorry_line,
            "filepath": filepath,
        },
        "message": message,
    }


def decide_true_placeholder_goal(is_true: bool, reason: str,
                                 filepath: str, sorry_line: int,
                                 demo_name: str) -> Optional[dict]:
    """Verdict de la porte « but trivial True », pur.

    L'observation (is_true / reason) vient de la sonde de compilation FX-5,
    qui exige Lean : le module ne la lance pas, il ne fait que decider de ce
    qu'elle a observe.

    Renvoie None quand la porte ne se declenche pas ; sinon un objet
    {"verdict": <dict de resultat>, "message": <texte affiche>}.
    """
    if not is_true:
        return None
    message = (
        f"REFUSED: sorry at {filepath}:{sorry_line} has the trivial goal "
        f"`True` (TRUE_PLACEHOLDER_GOAL, FX-5). {reason}"
    )
    return {
        "verdict": {
            "success": False,
            "skipped": True,
            "reason": "true_placeholder_goal",
            "detail": reason,
            "demo": demo_name,
            "sorry_line": sorry_line,
            "filepath": filepath,
        },
        "message": message,
    }


def decide_intractable(entry: dict, filepath: str, sorry_line: int,
                       demo_name: str) -> Optional[dict]:
    """Verdict de la porte « cible documentee intricable », pur.

    L'observation est l'entree de la base de connaissances (le fichier de
    baselines/intractable_targets.json est lu par l'organe) ; le module ne
    lit aucun fichier.

    Renvoie un objet {"verdict": <dict de resultat>, "message": <texte
    affiche>} ; l'appelant n'appelle cette fonction que sur une entree
    trouvee.
    """
    reason = entry.get("reason", "documented intractable")
    source = entry.get("source", "")
    message = (
        f"SKIPPED: sorry at {Path(filepath).name}:{sorry_line} is DOCUMENTED "
        f"INTRACTABLE (KB baselines/intractable_targets.json). "
        f"Identifier: {entry.get('identifier', '?')}. Reason: {reason}. "
        f"Source: {source}. Looping agents here only burns the budget — "
        f"the missing piece is new formalization, not search depth. "
        f"Remove the KB entry to re-enable once the formalization exists."
    )
    return {
        "verdict": {
            "success": False,
            "skipped": True,
            "reason": "documented_intractable",
            "detail": reason,
            "identifier": entry.get("identifier"),
            "source": source,
            "demo": demo_name,
            "sorry_line": sorry_line,
            "filepath": filepath,
        },
        "message": message,
    }
