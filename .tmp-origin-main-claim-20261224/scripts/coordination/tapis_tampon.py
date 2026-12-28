#!/usr/bin/env python3
"""Le tampon public `[TAMPON]` : le levier de frequence du tapis (#29540, T2).

Decision du mainteneur (30/11 08:27Z : « un vrai levier de controle de la
frequence de visite, a disposition de toute l'equipe de coordination ») et
reponse G1 / Q236 du 30/11 10:09Z : le levier est un **marqueur public en
commentaire d'issue**, pose par les seuls trois sieges de coordination. Le
Projet 73 cesse d'etre un etat du tapis -- il est illisible pour `myia-ai-01`
et son ecriture n'est plus verifiee (tableau de bord du 05/12).

Forme, une ligne, meme grammaire que les claims, le dernier marqueur gagnant :

    [TAMPON] lane <machine:workspace> -- prochain: AAAA-MM-JJ ; cadence: N ; motif: <phrase>
    [TAMPON] lane <machine:workspace> -- attend: #N ; motif: <phrase>
    [TAMPON] lane <machine:workspace> -- retire

Un tampon **retient** : il ecarte l'issue du tirage jusqu'a son echeance. Il ne
donne jamais de priorite et ne compte jamais comme une avancee (doctrine D.2 de
`docs/reference/tapis-historique.md`).

Deux choix de cette tranche, nommes :

- **La liste blanche est la seule garde en lecture.** Une `cadence: 1` est
  licite -- le mainteneur l'a prevue pour les cas chauds (doc D.7) ; refuser
  ici la cadence courte du write-path (`verifier_decision`) interdirait ce cas.
- **Un tampon ignore n'est jamais silencieux.** Lane non autorisee, lane
  illisible, date invalide, marqueur sans champ : le journal le porte, et le
  tirage le rend a cote de ses grains. Un levier qui ne mord pas sans le dire
  est le defaut que cette tranche existe pour fermer.

La lecture et la **pose** vivent ici, une seule grammaire pour les deux :
`forme_tampon` rend la ligne et la relit par le parseur avant de la livrer,
`poser_tampon` la poste et relit le corps publie ; les sieges passent par
`tapis_simple.py planifier --tampon`. La **migration** des dates du Project des
decisions en marqueurs passe par les deux (`tapis_simple.py migrer`). La
propagation fille vers parent dans la cle est une PR separee.

La grammaire (decoration de tete de ligne, blocs de code, lecture de `lane`) est
celle de `tapis_marqueurs` : une seule source, jamais une copie.
"""
from __future__ import annotations

import json
import re
import subprocess
import tempfile
from collections.abc import Callable
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path

try:  # execute comme module de paquet (tests) ou par chemin (CLI)
    from tapis_marqueurs import _ATTEND_RE, _DECOR, _FENCE_RE, _lane
except ImportError:  # pragma: no cover - chemin de paquet
    from coordination.tapis_marqueurs import _ATTEND_RE, _DECOR, _FENCE_RE, _lane

DEPOT = "jsboige/CoursIA"

#: Les trois sieges qui posent un tampon (G1, 30/11 10:09Z). Une autre lane est
#: lue, signalee « non autorisee », et ignoree.
LANES_AUTORISEES = frozenset({
    "myia-ai-01:CoursIA",
    "myia-po-2025:CoursIA-2",
    "myia-po-2028:CoursIA-3",
})

#: Meme sentinelle que `tapis_simple.JAMAIS` : une echeance qui ne tombe jamais.
JAMAIS = "2099-12-31"

#: Version du cache : a incrementer si les regles de lecture changent, sinon une
#: decision deja cachee survivrait a une correction du parseur.
VERSION_CACHE = 1

_TAMPON_RE = re.compile(_DECOR + r"\[\s*TAMPON\s*\](.*)$", re.MULTILINE | re.IGNORECASE)
_PROCHAIN_RE = re.compile(r"\bprochain\s*:\s*(\d{4})-(\d{2})-(\d{2})")
_CADENCE_RE = re.compile(r"\bcadence\s*:\s*(\d+)")
_RETIRE_RE = re.compile(r"\bretire\b", re.IGNORECASE)
_CITE_RE = re.compile(r"#(\d+)\b")
_MOTIF_RE = re.compile(r"\bmotif\s*:\s*([^\n;]*)", re.IGNORECASE)
#: Le champ qui fait d'un tampon un flux : ``flux: N%`` (T3-c, #29540). Source
#: unique : le module `tapis_flux` lit ce meme champ, il ne le reimplemente pas.
_FLUX_RE = re.compile(r"\bflux\s*:\s*(\d{1,3})\s*%", re.IGNORECASE)
#: Le champ de retrait, en position de champ : ``-- retire`` ou ``; retire``.
#: Le mot lu n'importe (un motif peut dire « on retire le lot ») : seule la
#: position compte, comme pour les autres champs.
_RETIRE_CHAMP_RE = re.compile(r"(?:;|--\s)\s*retire\s*(?:;|$)", re.IGNORECASE)


@dataclass(frozen=True)
class Tampon:
    """Un marqueur `[TAMPON]` lu en tete de ligne d'un commentaire."""

    numero: int
    quand: datetime
    lane: str | None
    reste: str


def _iso(d: datetime) -> str:
    return d.astimezone(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def _dt(texte: str | None) -> datetime:
    try:
        d = datetime.fromisoformat((texte or "").replace("Z", "+00:00"))
    except ValueError:
        return datetime.min.replace(tzinfo=UTC)
    return d if d.tzinfo else d.replace(tzinfo=UTC)


def _journal(numero: int, ev: Tampon | None, verdict: str, motif: str) -> dict:
    return {"numero": numero, "quand": _iso(ev.quand) if ev else None,
            "lane": ev.lane if ev else None, "verdict": verdict, "motif": motif}


def evenements(numero: int, commentaires: list[dict]) -> list[Tampon]:
    """Les marqueurs `[TAMPON]` des commentaires, dans l'ordre du fil.

    Un marqueur cite dans un bloc de code n'est pas un tampon : le corps est
    d'abord prive de ses fences, comme pour les claims.
    """
    evts: list[Tampon] = []
    for c in commentaires:
        texte = _FENCE_RE.sub("", c.get("body") or "")
        quand = _dt(c.get("created_at") or c.get("createdAt"))
        for m in _TAMPON_RE.finditer(texte):
            evts.append(Tampon(numero, quand, _lane(m.group(0), texte), m.group(1)))
    return sorted(evts, key=lambda e: (e.quand, e.reste))


def est_marqueur_de_flux_seul(reste: str) -> bool:
    """Ce marqueur ne porte-t-il qu'un flux (et aucun champ de tampon) ?

    Un flux **ajoute** de la profondeur, il ne retient rien : un marqueur qui
    ne porte que ``flux:`` n'est pas un tampon. Il ne decide donc de rien --
    et, pose *apres* une retenue, il ne l'annule pas : le tampon decide
    toujours (T3-c de #29540).

    Un marqueur qui porte un flux **et** un champ de tampon (``prochain:``,
    ``cadence:``, ``attend:``, ``retire``) reste un tampon : c'est le champ de
    tampon qui decide.
    """
    if not _FLUX_RE.search(reste):
        return False
    return not (_PROCHAIN_RE.search(reste) or _CADENCE_RE.search(reste)
                or _ATTEND_RE.search(reste) or _RETIRE_CHAMP_RE.search(reste))


def part_flux(reste: str) -> int | None:
    """La part d'un flux (le pourcentage du champ ``flux:``), ou ``None``.

    Expose pour le module qui lit le **meme** champ -- le flux declare
    (`tapis_flux.py`, T3-c de #29540) : une seule source pour la grammaire du
    flux, jamais une copie.
    """
    m = _FLUX_RE.search(reste)
    return int(m.group(1)) if m else None


def decision(evts: list[Tampon], *, ouverts: set[int] | None = None
             ) -> tuple[dict | None, list[dict]]:
    """La decision du dernier marqueur, et le journal (ignore compris).

    ``ouverts`` est l'ensemble des numeros d'issue ouverts : une retenue
    ``attend: #N`` tient tant que ``N`` est ouvert, et se leve a sa fermeture.
    Sans cet ensemble, la retenue tient (fail-closed) et le journal le dit.

    **Les marqueurs de flux seul sont ecartes avant le choix du dernier
    marqueur** : ils ne decide de rien et n'annulent pas une retenue posee
    avant eux (T3-c de #29540). Ils restent journalises -- jamais silencieux.
    """
    if not evts:
        return None, []
    retenus = [e for e in evts if not est_marqueur_de_flux_seul(e.reste)]
    ecarte = [_journal(e.numero, e, "ignore",
                       "marqueur de flux : il ne porte pas de champ de tampon "
                       "-- il ne decide de rien et n'annule pas une retenue")
              for e in evts if est_marqueur_de_flux_seul(e.reste)]
    if not retenus:
        return None, ecarte
    dernier = retenus[-1]

    def _j(verdict: str, motif: str) -> tuple[dict | None, list[dict]]:
        """Une sortie sans decision : le journal des ecarte, puis celui-ci."""
        return None, ecarte + [_journal(dernier.numero, dernier, verdict, motif)]

    if dernier.lane is None:
        return _j("ignore",
                  "lane illisible : un tampon sans lane ne peut pas etre autorise")
    if dernier.lane not in LANES_AUTORISEES:
        return _j("ignore",
                  f"lane {dernier.lane} non autorisee : seuls les trois sieges "
                  "de coordination posent un tampon")

    reste = dernier.reste
    prochain: str | None = None
    cadence: int | None = None
    attend = _ATTEND_RE.search(reste)
    m_prochain = _PROCHAIN_RE.search(reste)
    m_cadence = _CADENCE_RE.search(reste)

    if m_prochain:
        an, mois, jour = (int(x) for x in m_prochain.groups())
        try:
            prochain = datetime(an, mois, jour, tzinfo=UTC).strftime("%Y-%m-%d")
        except ValueError:
            return _j("ignore",
                      f"prochain illisible ({m_prochain.group(0)}) : "
                      "la date n'existe pas")
    if m_cadence:
        cadence = int(m_cadence.group(1)) or None  # `cadence: 0` efface

    notes: list[str] = []
    if attend:
        cites = [int(x) for x in _CITE_RE.findall(attend.group(1))]
        if not cites:
            prochain = JAMAIS  # arbitrage externe (Q...) : pas de levier de levee
            notes.append("attend sans numero : retenue sans levier de levee")
        elif ouverts is None:
            prochain = JAMAIS
            notes.append("attend: ouvert non mesure (fail-closed)")
        elif any(n in ouverts for n in cites):
            prochain = JAMAIS
            notes.append("attend: condition encore ouverte")
        else:
            notes.append("attend: condition levee, aucune retenue")

    if not (prochain or cadence):
        if attend:
            return _j("lu", " ; ".join(notes))
        if _RETIRE_RE.search(reste) and not m_prochain and not m_cadence:
            return _j("retire", "le dernier tampon retire la retenue")
        return _j("ignore",
                  "aucun champ exploitable (prochain, cadence, attend, retire)")

    d: dict = {"source": "tampon", "lane": dernier.lane, "quand": _iso(dernier.quand)}
    if prochain:
        d["prochain"] = prochain
    if cadence:
        d["cadence"] = cadence
    if _motif(reste):
        d["motif"] = _motif(reste)
    return d, ecarte + [_journal(dernier.numero, dernier, "lu",
                                 " ; ".join(notes) or "prochain/cadence applique")]


def _motif(reste: str) -> str | None:
    m = _MOTIF_RE.search(reste)
    return m.group(1).strip().rstrip(".") if m else None


def motif(reste: str) -> str | None:
    """Le motif d'un marqueur, lu par la regle unique.

    Expose pour les modules qui lisent la **meme** grammaire de marqueur -- le
    flux declare (`tapis_flux.py`, T3-c de #29540) : une seule source pour le
    motif, jamais une copie.
    """
    return _motif(reste)


def decisions(par_issue: dict[int, list[dict]], *,
              ouverts: set[int] | None = None) -> tuple[dict[int, dict], list[dict]]:
    """Les decisions par issue, et le journal de tous les tampons lus."""
    out: dict[int, dict] = {}
    journal: list[dict] = []
    for numero, commentaires in par_issue.items():
        d, j = decision(evenements(numero, commentaires), ouverts=ouverts)
        journal += j
        if d is not None:
            out[int(numero)] = d
    return out, journal


# --- lecture reseau ----------------------------------------------------------

def _gh(argv: list[str], timeout: int = 120) -> str:
    p = subprocess.run(["gh", *argv], capture_output=True, text=True, check=False,
                       encoding="utf-8", timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError((p.stderr or p.stdout or "gh").strip()[:300])
    return p.stdout


def _cache_lire(fichier: Path) -> dict:
    try:
        d = json.loads(fichier.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return d if isinstance(d, dict) and d.get("version") == VERSION_CACHE else {}


def _cache_ecrire(fichier: Path, cache: dict) -> None:
    try:
        fichier.parent.mkdir(parents=True, exist_ok=True)
        fichier.write_text(json.dumps({"version": VERSION_CACHE, **cache},
                                      ensure_ascii=False), encoding="utf-8")
    except OSError:
        pass  # un cache perdu coute des lectures, jamais un resultat


def _empiler(evts: list[Tampon]) -> list[dict]:
    return [{"quand": _iso(e.quand), "lane": e.lane, "reste": e.reste} for e in evts]


def _depiler(numero: int, liste: list[dict]) -> list[Tampon]:
    return [Tampon(numero, _dt(e.get("quand")), e.get("lane"), e.get("reste") or "")
            for e in liste]


def decisions_gh(issues: list[dict], cache_file: Path, *,
                 lire: Callable[[list[str]], str] | None = None,
                 plafond: int = 120) -> tuple[dict[int, dict], list[dict]]:
    """Cherche les issues qui portent `[TAMPON]` en commentaire et lit leur fil.

    Le cache porte les **marqueurs** d'un fil, par `updatedAt` (doc D.5) : une
    issue dont l'`updatedAt` n'a pas bouge n'est pas relue. La decision, elle,
    est recalulee a chaque tirage : une retenue ``attend: #N`` depend de l'etat
    d'une AUTRE issue, qui peut changer sans que celle-ci bouge -- cacher la
    decision la ferait survivre a la fermeture de ``N``.

    L'index de recherche de GitHub prend quelques minutes : un tampon pose a
    l'instant peut n'etre vu qu'au tirage suivant. Un depassement du plafond de
    fils est signale, jamais silencieux.
    """
    lire = lire or _gh
    journal: list[dict] = []
    try:
        brut = lire(["api", "-X", "GET", "search/issues",
                     "-f", f'q=repo:{DEPOT} is:issue "[TAMPON]" in:comments',
                     "-f", "sort=updated", "-f", "order=desc",
                     "-f", "per_page=100", "--paginate", "--slurp"])
        # `--paginate --slurp` rend une liste de pages ; une lecture simple rend la
        # page elle-meme. Les deux formes sont acceptees, et toutes les pages lues :
        # une seule page cacherait un tampon au-dela du centieme resultat.
        brut_json = json.loads(brut) or []
        items = [it for page in (brut_json if isinstance(brut_json, list) else [brut_json])
                 for it in ((page or {}).get("items") or [])]
    except (RuntimeError, ValueError, subprocess.SubprocessError, OSError) as exc:
        return {}, [_journal(0, None, "panne", f"recherche impossible : {exc}")]

    # Une issue fermee ne peut pas etre servie : son tampon n'a pas d'objet, et
    # elle n'est pas dans `lister_issues` (ouvertes seules) -- la lire couterait
    # un appel a chaque tirage pour rien.
    ouverts = {int(it["number"]) for it in issues}
    mis_a_jour = {int(it["number"]): (it.get("updatedAt") or "") for it in issues}
    items = [it for it in items
             if (it.get("state") or "open") == "open" and int(it["number"]) in ouverts]
    cache = _cache_lire(cache_file)
    entrees: dict[str, dict] = cache.get("entrees") or {}
    numeros = [int(it["number"]) for it in items][:plafond]
    if len(items) > plafond:
        journal.append(_journal(0, None, "ignore",
                                f"{len(items)} fils portent un tampon, {plafond} lus (plafond)"))
    # Un fil qui ne porte plus de tampon sort du cache.
    entrees = {k: v for k, v in entrees.items() if int(k) in set(numeros)}
    out: dict[int, dict] = {}
    for num in numeros:
        stamp = mis_a_jour.get(num, "")
        memo = entrees.get(str(num)) or {}
        if stamp and memo.get("updatedAt") == stamp and "tampons" in memo:
            evts = _depiler(num, memo["tampons"])
        else:
            try:
                brut = lire(["api", "-X", "GET", f"repos/{DEPOT}/issues/{num}/comments",
                             "-f", "per_page=100", "--paginate", "--slurp"])
                # `--slurp` rend une liste de pages ; un appel sans pagination
                # rend la page elle-meme. Les deux formes sont acceptees.
                pages = json.loads(brut) or []
                commentaires = [c for p in pages
                                for c in (p if isinstance(p, list) else [p])]
            except (RuntimeError, ValueError, subprocess.SubprocessError, OSError) as exc:
                journal.append(_journal(num, None, "panne", f"fil illisible : {exc}"))
                continue
            evts = evenements(num, commentaires)
            entrees[str(num)] = {"updatedAt": stamp, "tampons": _empiler(evts)}
        d, j = decision(evts, ouverts=ouverts)
        journal += j
        if d is not None:
            out[num] = d
    _cache_ecrire(cache_file, {"entrees": entrees})
    return out, journal


# --- la pose --------------------------------------------------------------------

#: Horloge de la relecture d'une forme : la decision lue ne depend pas de l'heure
#: du marqueur, seulement de sa ligne.
_EPOQUE = "2000-01-01T00:00:00Z"
_URL_COMMENTAIRE_RE = re.compile(r"issuecomment-(\d+)")
#: Les deux conditions qu'un siege peut nommer : une issue (`#N`, levee a sa
#: fermeture) ou une question user (`Q<id>`, retenue sans levier).
_CONDITION_RE = re.compile(r"#(\d+)|Q-?\w+")
#: Un motif ne porte ni champ (il serait lu comme tel) ni separateur de champ : le
#: parseur lit `motif:` jusqu'au premier `;`, et le marqueur s'arrete a la ligne.
_CHAMP_DANS_MOTIF_RE = re.compile(r"\b(?:attend|prochain|cadence)\s*:|;", re.IGNORECASE)
_DATE_RE = re.compile(r"(\d{4})-(\d{2})-(\d{2})")


def _date(texte: str) -> str | None:
    """La date normalisee, ou ``None`` si elle n'existe pas (lecture de ``decision``)."""
    m = _DATE_RE.fullmatch(texte)
    if not m:
        return None
    try:
        return datetime(*(int(x) for x in m.groups()), tzinfo=UTC).strftime("%Y-%m-%d")
    except ValueError:
        return None


def _condition(attend: str) -> tuple[str, list[int]]:
    """La condition demandee, normalisee, et les numeros d'issue qu'elle cite."""
    texte = (attend or "").strip()
    if texte.isdigit():
        texte = f"#{texte}"
    m = _CONDITION_RE.fullmatch(texte)
    if not m:
        raise ValueError(f"attend illisible ({attend}) : une issue (`#N`) ou une "
                         "question user (`Q<id>`)")
    return texte, ([int(m.group(1))] if m.group(1) else [])


def _motif_pose(motif: str | None, *, condition: bool) -> str:
    """Le motif sur une ligne, tel que la lecture le rendra ; vide s'il est absent.

    Un ecart entre le motif ecrit et le motif lu est refuse, jamais corrige en
    silence : la lecture coupe au premier `;`, lit `attend:` jusqu'en fin de ligne
    (un `#N` du motif deviendrait une condition) et abandonne le point final.
    """
    phrase = " ".join((motif or "").split())
    m = _CHAMP_DANS_MOTIF_RE.search(phrase)
    if m:
        raise ValueError(f"motif refuse ({m.group(0)}) : il ne porte ni champ (prochain:, "
                         "cadence:, attend:) ni separateur `;` -- une virgule le remplace")
    if condition and _CITE_RE.search(phrase):
        raise ValueError("motif refuse : avec `attend:`, un `#N` du motif deviendrait "
                         "une condition de la retenue")
    return phrase.rstrip(".")


def _relire(ligne: str, lane: str, *, prochain: str | None, cadence: int | None,
            condition: str | None, cites: list[int], phrase: str, retire: bool) -> None:
    """Relit la ligne par le parseur de lecture ; tout ecart est un refus."""
    lu, journal = decision(evenements(0, [{"body": ligne, "created_at": _EPOQUE}]), ouverts=None)
    dit = journal[0]["motif"] if journal else "marqueur non lu"
    if retire:
        if lu is not None or [j["verdict"] for j in journal] != ["retire"]:
            raise ValueError(f"retrait relu autrement ({dit})")
        return
    attendu = {"source": "tampon", "lane": lane, "motif": phrase or None,
               "prochain": JAMAIS if condition else prochain, "cadence": cadence or None}
    if lu is None:
        raise ValueError(f"forme non lue par le parseur ({dit})")
    ecarts = [k for k, v in attendu.items() if lu.get(k) != v]
    if ecarts:
        raise ValueError(f"forme relue autrement que demandee ({', '.join(ecarts)}) : {ligne}")
    if condition:
        m = _ATTEND_RE.search(ligne)
        lus = [int(x) for x in _CITE_RE.findall(m.group(1))] if m else []
        if lus != cites:
            raise ValueError(f"condition relue autrement ({lus} pour {cites})")


def siege(lane: str) -> str:
    """La lane demandee, si c'est un siege de coordination, ou ``ValueError``.

    La garde fail-closed de la pose, en miroir de la liste blanche de la
    lecture : une autre lane ne produit aucune ligne. La migration des dates du
    Project l'invoque avant toute lecture, pour refuser sans attendre le reseau.
    """
    lane = (lane or "").strip()
    if not lane:
        raise ValueError("aucune lane : un tampon sans lane ne peut pas etre autorise "
                         "(--lane <machine:workspace>)")
    if lane not in LANES_AUTORISEES:
        raise ValueError(f"lane {lane} non autorisee : seuls les trois sieges de "
                         "coordination posent un tampon")
    return lane


#: Le motif d'un tampon migre : le Project garde une date, jamais la raison du
#: decalage, et un marqueur qui n'est pas un retrait exige un motif.
MOTIF_MIGRATION = "date migree du Project des decisions, posee au tableau sans motif"


def forme_tampon(lane: str, *, prochain: str | None = None, cadence: int | None = None,
                 attend: str | None = None, motif: str | None = None,
                 retire: bool = False) -> str:
    """La ligne du marqueur a poser, ou ``ValueError`` (motif du refus).

    Garde fail-closed, en miroir de la liste blanche de la lecture : une lane qui
    n'est pas un siege de coordination ne produit aucune ligne. Un tampon qui
    n'est pas un retrait porte un motif -- la raison du decalage est ce que le
    marqueur existe pour garder, et le Project ne la gardait pas.

    Un champ absent du nouveau marqueur efface celui de l'ancien (le dernier
    marqueur gagnant) : ``cadence`` nulle s'ecrit donc absente -- ``cadence: 0``
    ne se lit pas (test de la lecture).
    """
    lane = siege(lane)
    if prochain and prochain != JAMAIS:
        valide = _date(prochain)
        if not valide:
            raise ValueError(f"prochain illisible ({prochain}) : la date n'existe pas")
        prochain = valide
    if cadence is not None and cadence < 0:
        raise ValueError(f"cadence negative ({cadence})")
    condition, cites = _condition(attend) if attend else (None, [])
    champs = [nom for nom, pose in (("prochain", prochain), ("cadence", cadence),
                                    ("attend", condition)) if pose]
    if retire and champs:
        raise ValueError(f"`retire` ne s'accompagne d'aucun champ ({', '.join(champs)}) : "
                         "le dernier marqueur gagnant, un champ pose l'emporterait sur le retrait")
    phrase = _motif_pose(motif, condition=bool(condition))
    if not retire and not champs:
        raise ValueError("aucun champ (prochain, cadence, attend, retire)")
    if not phrase and not retire:
        raise ValueError("aucun motif : la raison du decalage est ce que le marqueur "
                         "existe pour garder (--motif <une phrase>)")
    parties = []
    if prochain:
        parties.append(f"prochain: {prochain}")
    if cadence:
        parties.append(f"cadence: {int(cadence)}")
    if condition:
        parties.append(f"attend: {condition}")
    if retire:
        parties.append("retire")
    if phrase:
        parties.append(f"motif: {phrase}")
    ligne = f"[TAMPON] lane {lane} -- " + " ; ".join(parties)
    _relire(ligne, lane, prochain=prochain, cadence=cadence, condition=condition,
            cites=cites, phrase=phrase, retire=retire)
    return ligne


def poser_tampon(numero: int, ligne: str, *,
                 poster: Callable[[list[str]], str] | None = None,
                 relire: Callable[[list[str]], str] | None = None) -> dict:
    """Poste ``ligne`` en commentaire de l'issue, puis relit le corps publie.

    Forme sure de ``gh-posting-hygiene.md`` : ``gh issue comment N --body-file``,
    jamais ``-f body=``. Le corps publie doit etre la ligne, mot pour mot, sinon
    ``RuntimeError`` : un tampon pose et mal lu ne se decouvrirait qu'au tirage
    suivant, par une issue qui resterait servie.
    """
    poster = poster or _gh
    relire = relire or _gh
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", newline="\n", suffix=".md",
                                     delete=False) as f:
        f.write(ligne + "\n")
        chemin = Path(f.name)
    try:
        sortie = poster(["issue", "comment", str(numero), "--repo", DEPOT,
                         "--body-file", str(chemin)])
    finally:
        chemin.unlink(missing_ok=True)
    m = _URL_COMMENTAIRE_RE.search(sortie or "")
    if not m:
        raise RuntimeError(f"commentaire de #{numero} introuvable dans la sortie de gh : "
                           "le fil dit s'il a ete poste")
    identifiant = int(m.group(1))
    corps = relire(["api", f"repos/{DEPOT}/issues/comments/{identifiant}",
                    "--jq", ".body"])
    if (corps or "").strip() != ligne.strip():
        raise RuntimeError(f"corps publie different de la ligne demandee sur #{numero} "
                           f"(commentaire {identifiant}) : {len(corps or '')} caractere(s) "
                           f"lus pour {len(ligne)} attendu(s)")
    return {"numero": numero, "id": identifiant, "url": (sortie or "").strip()}
