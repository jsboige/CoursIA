"""La demande de backend d'execution Lean : elle appartient a l'appelant.

L'organe d'execution Lean (``scripts/lean/lean_exec.py``) REFUSE de choisir
un backend quand un lac porte un cache dont l'origine est inconnue : se
tromper de backend coute une a deux heures de recompilation de Mathlib. Ce
refus reste intact, cote organe, et il n'est pas contourne ici.

Ce module porte la PART APPELANT. Il separe la demande EXPLICITE (option du
lanceur, ou variable d'environnement deja lue par le client
``lean_notebook_utils``) de l'absence de demande, et n'invente jamais un
backend : sans demande, l'organe tranche seul -- et refuse quand la preuve
de l'origine du cache manque.

Ce que la revue du coordinateur du 29/12/2026 demande sur #35514 : « garder
le refus ; que le lanceur du prouveur passe ``LEAN_EXEC_BACKEND``, que la
fonction lit deja ».

Aucun effet de bord ici : ni lecture, ni ecriture, ni import de l'organe. Le
module ne connait que les NOMS de backend que l'organe accepte, pour refuser
une demande fautive AVANT tout lancement.
"""

from __future__ import annotations

from typing import MutableMapping

#: Backends que le lanceur accepte comme demandes explicites. L'organe
#: accepte aussi ``auto`` (sa valeur par defaut), mais ``auto`` herite de
#: l'environnement n'est pas une demande : le client doit laisser l'organe
#: choisir par defaut. Toute autre valeur explicite est refusee plus tot,
#: avant de stubber la cible ou de prendre le verrou d'arbre.
BACKENDS_ORGANE: tuple[str, ...] = ("native", "wsl")

#: La variable d'environnement qui porte la demande jusqu'au client
#: ``lean_notebook_utils`` (``_organ_run``), qui la transmet a l'organe sous
#: forme de ``--backend``.
VARIABLE_ENV: str = "LEAN_EXEC_BACKEND"


class DemandeBackendInvalide(ValueError):
    """La demande de backend n'est pas un backend que l'organe accepte."""


def decider_backend(
    valeur_cli: str | None,
    env: MutableMapping[str, str],
) -> tuple[str | None, str]:
    """Rend le backend demande et le motif de la decision.

    Priorite : l'option du lanceur l'emporte sur la variable
    d'environnement (une demande explicite de l'appelant est plus precise
    qu'un environnement herite) ; sans l'une ni l'autre, AUCUN backend
    n'est demande et l'organe decide seul.

    Lève ``DemandeBackendInvalide`` si la demande n'est pas un backend que
    l'organe accepte : une faute de frappe ne doit pas partir en run et
    finir en refus opaque de l'organe.
    """
    if valeur_cli is not None:
        demande = valeur_cli.strip()
        if demande not in BACKENDS_ORGANE:
            raise DemandeBackendInvalide(
                f"backend demande '{valeur_cli}' hors de "
                f"{list(BACKENDS_ORGANE)}"
            )
        return demande, "demande explicite du lanceur (--lean-backend)"
    depuis_env = (env.get(VARIABLE_ENV) or "").strip()
    if depuis_env == "auto":
        return (
            None,
            f"{VARIABLE_ENV}=auto herite : aucune demande explicite, "
            "l'organe garde son backend par defaut",
        )
    if depuis_env:
        if depuis_env not in BACKENDS_ORGANE:
            raise DemandeBackendInvalide(
                f"{VARIABLE_ENV}='{depuis_env}' hors de "
                f"{list(BACKENDS_ORGANE)}"
            )
        return depuis_env, f"demande heritee de {VARIABLE_ENV}"
    return (
        None,
        "aucune demande : l'organe decide (il refuse quand l'origine du "
        "cache est inconnue)",
    )


def appliquer_backend(
    valeur_cli: str | None,
    env: MutableMapping[str, str],
) -> tuple[str | None, str]:
    """Applique la decision dans l'environnement du processus.

    Rend le backend retenu et le motif. Une demande explicite est transmise ;
    ``auto`` herite est retire pour que le client omette ``--backend`` et que
    le defaut de l'organe s'applique. L'organe garde ainsi la main, refus compris.
    """
    backend, motif = decider_backend(valeur_cli, env)
    if backend is not None:
        env[VARIABLE_ENV] = backend
    elif (env.get(VARIABLE_ENV) or "").strip() == "auto":
        env.pop(VARIABLE_ENV, None)
    return backend, motif
