"""Etat de preuve Lean type pour le carnet Lean-09 (issue #31056).

Le paquet `lean09_sk` confiait ses verifications a `lean_runner.LeanRunner` :
un processus `lean` relance a chaque appel, dont la sortie texte etait relue
-- les buts restants de `verify_tactic_step` etaient reconnus en cherchant la
chaine "unsolved goals" dans le message d'erreur.

`LeanInteractRunner` tient un REPL Lean vivant (paquet `lean_interact`) et
rend l'etat de preuve que le REPL type lui-meme :

- `Command` -> `messages` (severite, texte) et `sorries` (buts restants) ;
- `ProofStep` -> `goals` (buts apres une tactique) et `proof_status`.

`verify()` et `verify_tactic()` servent les plugins ; `run()` garde la forme
de `LeanRunner.run` (LeanResult) pour `check_lemma_type`.

Le demarrage est paresseux : importer ce module ne lance ni REPL ni import
de `lean_interact` (l'import du paquet reste muet, cf. test_lean09_sk_import).
"""
from __future__ import annotations

import logging
import os
import shutil
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import List, Optional

from lean_runner import LeanResult

# Projet lake minimal et REPL compile, surchargeables par l'environnement.
DEFAULT_PROJECT_DIR = "~/lean-projects/notebook_context"
DEFAULT_REPL_DIR = "~/repl"


@dataclass
class MessageLean:
    """Message du compilateur Lean, tel que le REPL le type."""

    severity: str
    data: str


@dataclass
class EtatPreuve:
    """Verdict d'une commande Lean : messages types + buts restants (sorries)."""

    code: str
    success: bool
    messages: List[MessageLean] = field(default_factory=list)
    buts_restants: List[str] = field(default_factory=list)
    exec_time_ms: float = 0.0

    @property
    def erreurs(self) -> List[str]:
        return [m.data for m in self.messages if m.severity == "error"]

    @property
    def sortie(self) -> str:
        return "\n".join(m.data for m in self.messages if m.severity != "error")


@dataclass
class EtapeTactique:
    """Etat de preuve apres une tactique (reponse `ProofStepResponse`)."""

    tactique: str
    valide: bool
    goals: List[str] = field(default_factory=list)
    proof_status: str = ""
    messages: List[MessageLean] = field(default_factory=list)
    erreur: Optional[str] = None
    exec_time_ms: float = 0.0


def config_lean_interact(
    project_dir: Optional[str] = None, repl_dir: Optional[str] = None
):
    """Configuration du REPL Lean, surchargeable par l'environnement.

    LEAN_INTERACT_PROJECT_DIR (defaut ~/lean-projects/notebook_context) :
    projet lake minimal (lakefile.lean + lean-toolchain). LEAN_INTERACT_REPL_DIR
    (defaut ~/repl) : REPL compile ; il n'est pris que si son lean-toolchain
    egale celui du projet, car Lean refuse les DLL d'une autre toolchain.
    """
    from lean_interact import LeanREPLConfig, LocalProject

    project = os.path.expanduser(
        project_dir or os.getenv("LEAN_INTERACT_PROJECT_DIR", DEFAULT_PROJECT_DIR)
    )
    repl = os.path.expanduser(repl_dir or os.getenv("LEAN_INTERACT_REPL_DIR", DEFAULT_REPL_DIR))
    if not Path(project).is_dir():
        raise RuntimeError(
            f"Projet Lean introuvable : {project} -- attendu : lakefile.lean + lean-toolchain "
            "(LEAN_INTERACT_PROJECT_DIR pour le designer)"
        )

    options = {"project": LocalProject(directory=project, auto_build=False)}
    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    if os.path.exists(lake):
        options["lake_path"] = lake
    jeton_projet = Path(project) / "lean-toolchain"
    jeton_repl = Path(repl) / "lean-toolchain"
    if (
        jeton_projet.is_file()
        and jeton_repl.is_file()
        and jeton_projet.read_text(encoding="utf-8").strip()
        == jeton_repl.read_text(encoding="utf-8").strip()
    ):
        options.update(local_repl_path=repl, build_repl=False)
    return LeanREPLConfig(**options)


class LeanInteractRunner:
    """Runner de verification Lean-09 adosse au REPL de `lean_interact`.

    Le serveur (et son REPL) n'est demarre qu'au premier appel.
    """

    def __init__(self, project_dir: Optional[str] = None, repl_dir: Optional[str] = None):
        self._project_dir = project_dir
        self._repl_dir = repl_dir
        self._server = None

    def _get_server(self):
        if self._server is None:
            # `lean_interact.utils` journalise deux lignes INFO a l'import sous
            # Windows (etat des chemins longs) avec un chemin absolu du poste
            # et sa sortie rich part en `display_data` dans le carnet : un
            # filtre sur le logger les avale pendant l'import seulement, puis
            # le niveau passe a WARNING comme dans Lean-08.
            journal = logging.getLogger("lean_interact")

            class _Silence:
                def filter(self, record):
                    return False

            silence = _Silence()
            journal.addFilter(silence)
            try:
                import lean_interact  # noqa: F401
            finally:
                journal.removeFilter(silence)
            from lean_interact import LeanServer

            journal.setLevel(logging.WARNING)
            self._server = LeanServer(config_lean_interact(self._project_dir, self._repl_dir))
        return self._server

    def verify(self, code: str) -> EtatPreuve:
        """Execute `code` comme une commande Lean et rend l'etat de preuve type."""
        # `_get_server()` d'abord : c'est lui qui importe `lean_interact`
        # sous filtre (les imports ci-dessous ne font que le relire).
        serveur = self._get_server()
        from lean_interact import Command

        debut = time.time()
        etat = serveur.run(Command(cmd=code))
        duree = round((time.time() - debut) * 1000, 2)
        messages = [MessageLean(m.severity, m.data) for m in etat.messages]
        buts = [s.goal for s in etat.sorries]
        return EtatPreuve(
            code=code,
            success=not etat.has_errors() and not buts,
            messages=messages,
            buts_restants=buts,
            exec_time_ms=duree,
        )

    def run(self, code: str) -> LeanResult:
        """Surface de `LeanRunner.run` : meme LeanResult, verdict du REPL.

        `exit_code` suit la convention de `LeanResult` : 0 = tous les buts
        prouves, 1 = erreur ou but restant.
        """
        etat = self.verify(code)
        erreurs = etat.erreurs
        if etat.buts_restants and not erreurs:
            erreurs = ["Buts restants :\n" + "\n\n".join(etat.buts_restants)]
        return LeanResult(
            success=etat.success,
            output=etat.sortie,
            errors="\n".join(erreurs),
            code=code,
            exit_code=0 if etat.success else 1,
            backend="lean_interact",
        )

    def verify_tactic(self, theoreme: str, tactiques: List[str]) -> List[EtapeTactique]:
        """Applique `tactiques` une a une a `theoreme` et rend l'etat type de chaque pas.

        Le theoreme est pose avec une preuve `sorry`, dont le REPL rend le
        `proof_state` ; chaque tactique y est appliquee par un `ProofStep`,
        qui rend les buts restants typés (`goals`) ou un `LeanError`.
        La premiere tactique invalide arrete la chaine. Une liste vide ne pose
        rien : elle rend une unique etape en erreur, sans demarrer le REPL.
        """
        if not tactiques:
            return [
                EtapeTactique(
                    tactique="",
                    valide=False,
                    proof_status="Error",
                    erreur="aucune tactique fournie",
                )
            ]
        # `_get_server()` d'abord : c'est lui qui importe `lean_interact`
        # sous filtre (les imports ci-dessous ne font que le relire).
        serveur = self._get_server()
        from lean_interact import Command, ProofStep
        from lean_interact.interface import LeanError

        tete = serveur.run(Command(cmd=f"{theoreme} := sorry"))
        if not tete.sorries or tete.sorries[0].proof_state is None:
            message = (
                "\n".join(m.data for m in tete.messages if m.severity == "error")
                or "aucun but ouvert pour ce theoreme"
            )
            return [
                EtapeTactique(
                    tactique="",
                    valide=False,
                    proof_status="Error",
                    messages=[MessageLean(m.severity, m.data) for m in tete.messages],
                    erreur=message,
                )
            ]
        etat_preuve = tete.sorries[0].proof_state
        etapes: List[EtapeTactique] = []
        for tactique in tactiques:
            debut = time.time()
            reponse = serveur.run(ProofStep(proof_state=etat_preuve, tactic=tactique))
            duree = round((time.time() - debut) * 1000, 2)
            if isinstance(reponse, LeanError):
                etapes.append(
                    EtapeTactique(
                        tactique=tactique,
                        valide=False,
                        proof_status="Error",
                        erreur=reponse.message,
                        exec_time_ms=duree,
                    )
                )
                break
            etapes.append(
                EtapeTactique(
                    tactique=tactique,
                    valide=True,
                    goals=list(reponse.goals),
                    proof_status=reponse.proof_status,
                    messages=[MessageLean(m.severity, m.data) for m in reponse.messages],
                    exec_time_ms=duree,
                )
            )
            etat_preuve = reponse.proof_state
            if not reponse.goals:
                break
        return etapes
