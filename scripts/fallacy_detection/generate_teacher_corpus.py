#!/usr/bin/env python3
"""Generation du corpus enseignant de Phase 2 (EPIC #10355, issue #17578).

La tranche A (``cartesian_dataset_builder``) decide *quelles* paires
``(scenario, noeud)`` entrent dans le dataset et rend le prompt qu'un LLM
enseignant recevra ; elle ne produit aucun texte. Ce module est la **tranche B** :
il fait tourner le maitre sur ces prompts et **mesure** ce qu'il rend.

Trois proprietes sont mesurees, pas supposees :

1. **Le maitre rend un texte.** Une generation vide, ou trop courte pour porter
   les 2-4 phrases demandees, est **regeneree** : le plancher ``min_tokens``
   signale une sortie degeneree, il ne la filtre pas en silence.
2. **La circularite est nulle, et verifiee sur la SORTIE.** Le prompt ne
   transmet jamais les champs ``example_*`` du noeud (propriete de la tranche A) ;
   ce module verifie que le texte produit n'en contient pas non plus. Compter
   seulement sur la conception du prompt supposerait le resultat.
3. **Le texte est reclassable sur son propre noeud.** Chaque generation passe un
   **controle aller-retour** : un second passage, a temperature nulle, choisit le
   noeud parmi le noeud cible et ``k`` distracteurs de meme polarite. Le verdict
   est la **majorite de ``votes`` tours** : mesure faite sur 24 paires, environ
   la moitie des echecs d'un tir unique est de la variance d'echantillonnage
   (generation a temperature non nulle), donc un tir unique jetterait du bon
   texte.

Le client HTTP est **injecte** (``Teacher``) : les tests font tourner toute la
mecanique sans reseau, et la mesure de tete n'appelle jamais le hub depuis la CI.

Usage::

    python -m fallacy_detection.generate_teacher_corpus --out <dossier> --split val --limit 24

En mode ``--hard-distractors`` (opt-in, defaut inchange), chaque tour de vote
pose **deux** questions : l'une a distracteurs tires d'abord parmi les noeuds
difficiles (freres, parent, homonymes), l'autre a distracteurs aleatoires
**exclusivement** — le rapport publie alors deux taux separes.

Le **rapport** d'un run se reconstruit depuis son checkpoint, sans rappeler le
maitre et sans reseau : ``--report-only`` rejoue ``summarise`` sur les
enregistrements deja produits (voir ``rebuild_report``). C'est ce qui remet un
rapport committe en accord avec le code quand un correctif de fidelite change ce
que le rapport publie.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import random
import re
import sys
import time
import urllib.error
import urllib.request
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Callable, Iterable, Optional, Protocol, Sequence

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from fallacy_detection import cartesian_dataset_builder as B  # noqa: E402

_REPO_ROOT = Path(__file__).resolve().parents[2]
PHASE2_DIR = _REPO_ROOT / "MyIA.AI.Notebooks/GenAI/FallacyDetection/data/phase2"
DEFAULT_OUT = _REPO_ROOT / "MyIA.AI.Notebooks/GenAI/FallacyDetection/data/teacher"

DEFAULT_HUB_URL = "http://192.168.0.47:5002/v1/chat/completions"
DEFAULT_MODEL = "qwen3.6-35b-a3b"
DEFAULT_API_KEY_ENV = "VLLM_API_KEY_MEDIUM"

# En dessous, la sortie ne peut pas porter les 2-4 phrases demandees (mesure du
# 2026-10-09 : une paire avait rendu 14 tokens avant de rendre juste au tirage
# suivant). C'est un seuil de *regeneration*, pas de rejet.
MIN_COMPLETION_TOKENS = 25
DEFAULT_MAX_TOKENS = 300
DEFAULT_VOTES = 3
DEFAULT_DISTRACTORS = 5
DEFAULT_RETRIES = 2

_ALPHABET = "ABCDEFGH"

# Un marqueur explicite passe avant tout balayage : « reponse : B », « option C ».
_MARKER = re.compile(r"(?:r[eé]ponse|option|choix|letter|answer)\s*:?\s*([A-H])",
                     re.IGNORECASE)

# Jeton qui est un mot courant en minuscules : « a » (avoir) n'est pas un vote,
# mais « A » majuscule en est un. Le laisser passer faisait lire « … ne
# correspond a aucune option » comme un vote pour le candidat A — un tour rate
# en silence.
_WORD_TOKENS = {"a"}

# Cadre de la question de reclassement, par langue de consigne : (ouverture,
# question, consigne de reponse, separateur titre/definition). Le francais est
# celui qui a produit le corpus committe (``data/teacher/val_fr.jsonl``) : il
# reste octet pour octet identique, pour que les mesures FR restent comparables.
# Toute autre langue recoit le cadre anglais, la convention de ``render_prompt``
# (consigne en anglais, seul le contenu dans ``lang``). Avant ce cadre, une
# generation ``--lang en`` etait reclassee par une question francaise portant des
# candidats anglais.
_CHOICE_FRAMES = {
    "fr": ("Voici un texte :",
           "Quel sophisme/caractere argumentatif illustre-t-il le mieux ?",
           "Reponds uniquement par la lettre.",
           " : "),
    "en": ("Here is a text:",
           "Which fallacy or argumentative virtue does it illustrate best?",
           "Answer with the letter only.",
           ": "),
}


# --------------------------------------------------------------------------
# Client enseignant
# --------------------------------------------------------------------------

@dataclass(frozen=True)
class Reply:
    """Ce qu'un maitre rend pour un prompt."""

    text: str
    completion_tokens: int
    finish_reason: str
    prompt_tokens: int = 0
    response_model: Optional[str] = None


class Teacher(Protocol):
    """Interface minimale : deux appels, la generation et le vote de reclassement."""

    def complete(self, prompt: str, *, max_tokens: int, temperature: float) -> Reply:
        """Rend une completion pour ``prompt``."""


class HubTeacher:
    """Client du hub vLLM (endpoint compatible OpenAI).

    Le dialecte *thinking* est porte ici et nulle part ailleurs : ce catalogue
    est servi par vLLM, qui lit ``chat_template_kwargs.enable_thinking``. Un
    ``enable_thinking`` au niveau racine est **ignore** et le budget part
    entierement en ``reasoning_tokens`` (contenu vide, ``finish_reason: length``).
    Certains modeles servis raisonnent malgre ce drapeau ; ``reasoning_effort``
    borne alors la part du budget, et n'est envoye que s'il est demande.
    """

    def __init__(self, url: str = DEFAULT_HUB_URL, model: str = DEFAULT_MODEL,
                 api_key: Optional[str] = None, api_key_env: str = DEFAULT_API_KEY_ENV,
                 timeout: float = 180.0, sleep: Callable[[float], None] = time.sleep,
                 reasoning_effort: Optional[str] = None):
        self.url = url
        self.model = model
        self.reasoning_effort = reasoning_effort
        self.api_key = api_key if api_key is not None else os.getenv(api_key_env)
        if not self.api_key:
            raise ValueError(
                f"{api_key_env} absente de l'environnement : le module ne pose aucun "
                "repli litteral (hygiene des secrets).")
        self.timeout = timeout
        self._sleep = sleep

    def complete(self, prompt: str, *, max_tokens: int = DEFAULT_MAX_TOKENS,
                 temperature: float = 0.8) -> Reply:
        request = {
            "model": self.model,
            "messages": [{"role": "user", "content": prompt}],
            "temperature": temperature,
            "max_tokens": max_tokens,
            "chat_template_kwargs": {"enable_thinking": False},
        }
        if self.reasoning_effort:
            request["reasoning_effort"] = self.reasoning_effort
        body = json.dumps(request).encode("utf-8")
        req = urllib.request.Request(self.url, data=body, headers={
            "Authorization": f"Bearer {self.api_key}",
            "Content-Type": "application/json",
        })
        last: Optional[Exception] = None
        for attempt in range(3):
            try:
                with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                    payload = json.load(resp)
                break
            except (urllib.error.URLError, TimeoutError, json.JSONDecodeError) as exc:
                last = exc
                if attempt == 2:
                    raise
                self._sleep(2.0 * (attempt + 1))
        else:  # pragma: no cover - la boucle sort par break ou raise
            raise RuntimeError("injoignable") from last
        choice = payload["choices"][0]
        usage = payload.get("usage") or {}
        message = choice.get("message") or {}
        return Reply(
            text=(message.get("content") or "").strip(),
            completion_tokens=int(usage.get("completion_tokens") or 0),
            finish_reason=str(choice.get("finish_reason") or ""),
            prompt_tokens=int(usage.get("prompt_tokens") or 0),
            response_model=payload.get("model"),
        )


# --------------------------------------------------------------------------
# Controle aller-retour
# --------------------------------------------------------------------------

def node_key(pair: B.Pair) -> str:
    return ("F" if pair.polarity == "fallacy" else "V") + str(pair.node_pk)


def build_hard_peers(texts: dict,
                     fallacies: Optional[Sequence[B.Node]] = None,
                     virtues: Optional[Sequence[B.Node]] = None) -> dict[str, list[str]]:
    """Noeuds difficiles par cle : freres, parent, homonymes de titre FR.

    Tout se derive de la taxonomie elle-meme — le ``path`` de chaque noeud
    (freres = meme parent, le noeud parent lui-meme, et les enfants en
    reciproque) et le titre FR partage (homonymes) — sans aucune colonne
    editoriale. La revue amont du 2026-10-21 l'a mesure : a 5 distracteurs
    tires au hasard parmi ~1 400
    sophismes, la probabilite d'attraper un noeud difficile est de ~2,8 % par
    paire, donc le taux d'aller-retour mesure « plus proche que 5 tires au
    hasard », pas la discrimination fine dans la taxonomie.

    La polarite est respectee (un sophisme difficile pour un sophisme) et la
    cle elle-meme jamais listee parmi ses pairs.
    """
    nodes = [*(fallacies if fallacies is not None else B.load_fallacies()),
             *(virtues if virtues is not None else B.load_virtues())]
    paths = {n.key: n.path for n in nodes}
    by_path = {(key[0], path): key for key, path in paths.items()}
    by_parent: dict[tuple[str, str], list[str]] = {}
    for key, path in paths.items():
        parent = path.rsplit(".", 1)[0] if "." in path else ""
        if parent:
            by_parent.setdefault((key[0], parent), []).append(key)
    titles: dict[str, list[str]] = {}
    for key in paths:
        title = texts["nodes"].get(key, {}).get("fr", ("",))[0]
        if title:
            titles.setdefault(title.strip().casefold(), []).append(key)
    hard: dict[str, list[str]] = {}
    for key, path in paths.items():
        parent = path.rsplit(".", 1)[0] if "." in path else ""
        peers: list[str] = []
        if parent:
            # Freres (meme parent) puis le noeud parent lui-meme, s'il existe.
            peers.extend(k for k in by_parent.get((key[0], parent), []) if k != key)
            parent_key = by_path.get((key[0], parent))
            if parent_key is not None:
                peers.append(parent_key)
        # Enfants : la reciproque du parent — un noeud interne se reconnait
        # aussi parmi ceux qu'il subsume, sinon le parent serait difficile pour
        # l'enfant sans que l'enfant le soit pour lui.
        peers.extend(k for k in by_parent.get((key[0], path), []) if k != key)
        title = texts["nodes"].get(key, {}).get("fr", ("",))[0]
        if title:
            peers.extend(k for k in titles.get(title.strip().casefold(), []) if k != key)
        dedup: list[str] = []
        for peer in peers:
            if peer != key and peer not in dedup:
                dedup.append(peer)
        hard[key] = dedup
    return hard


def pick_distractors(key: str, node_keys: Sequence[str], k: int,
                     rng: random.Random, hard_peers: Optional[dict] = None,
                     exclude: Iterable[str] = ()) -> list[str]:
    """``k`` noeuds de meme polarite que ``key``, hors ``key`` lui-meme.

    La polarite est respectee : opposer un sophisme a une vertu rendrait le
    controle trivial et ne mesurerait plus la discrimination reelle.

    Sans ``hard_peers``, le tirage est purement aleatoire (comportement
    historique, consommation de ``rng`` identique). Avec ``hard_peers`` (index
    rendu par :func:`build_hard_peers`), les noeuds difficiles sont tires
    **d'abord**, puis completes au hasard. ``exclude`` retire des candidats les
    cles listees — c'est ce qui rend le controle aleatoire *propre* en mode
    difficile : ses distracteurs ne doivent contenir aucun noeud difficile,
    sinon les deux taux mesures ne seraient pas attribuables.
    """
    excluded = set(exclude)
    same = [other for other in node_keys
            if other[0] == key[0] and other != key and other not in excluded]
    if len(same) < k:
        raise ValueError(f"pas assez de noeuds de polarite {key[0]!r} pour {k} distracteurs")
    if hard_peers is None:
        return rng.sample(same, k)
    hard = [p for p in hard_peers.get(key, []) if p in same]
    n_hard = min(k, len(hard))
    chosen = rng.sample(hard, n_hard) if n_hard else []
    if n_hard < k:
        rest = [other for other in same if other not in chosen]
        chosen += rng.sample(rest, k - n_hard)
    return chosen


def build_choice_question(text: str, candidates: Sequence[str], texts: dict,
                          lang: str) -> str:
    """Question de reclassement : le texte, puis les candidats lettres.

    Le libelle et la definition sont tronques : le controle porte sur le
    **choix**, pas sur une lecture exhaustive de la taxonomie.

    Les candidats sont dans ``lang`` ; le cadre de la question est en francais
    pour ``fr``, en anglais pour toute autre langue (voir ``_CHOICE_FRAMES``).
    """
    intro, question, instruction, sep = _CHOICE_FRAMES.get(lang, _CHOICE_FRAMES["en"])
    lines = []
    for index, key in enumerate(candidates):
        title, definition, _ = texts["nodes"][key][lang]
        lines.append(f"{_ALPHABET[index]}. {title}{sep}{definition[:140]}")
    return (
        f"{intro}\n\n{text}\n\n{question}\n"
        + "\n".join(lines)
        + f"\n\n{instruction}"
    )


def parse_choice(answer: str, candidates: Sequence[str]) -> Optional[str]:
    """Lettre choisie par le maitre, resolue en cle de noeud.

    Deux passes, dans cet ordre : un **marqueur explicite** (``reponse : B``,
    ``option C``), puis un **jeton d'une seule lettre** (``B``, ``b.``, ``(C)``).

    Balayer la reponse caractere par caractere — la premiere version — lisait
    l'article « La » ou le mot « aucune » comme un vote pour le candidat A : sur
    un corpus de plusieurs milliers de paires, ces tours faux se fondent dans le
    taux d'aller-retour sans laisser de trace. Un tour sans lettre exploitable
    rend ``None`` : c'est « non mesure », jamais un vote.

    Le prix de la prudence est assume : une reponse qui serait le seul caractere
    ``a`` minuscule n'est pas comptee, parce qu'elle est indiscernable du verbe
    « a ».
    """
    text = (answer or "").strip()
    if not text:
        return None
    marker = _MARKER.search(text)
    if marker:
        index = _ALPHABET.find(marker.group(1).upper())
        if 0 <= index < len(candidates):
            return candidates[index]
    for token in text.split():
        stripped = token.strip(".,;:!?)\"'()[]")
        if len(stripped) != 1 or stripped in _WORD_TOKENS:
            continue
        index = _ALPHABET.find(stripped.upper())
        if 0 <= index < len(candidates):
            return candidates[index]
    return None


def majority(picks: Iterable[Optional[str]], target: str) -> Optional[bool]:
    """``True`` si ``target`` est majoritaire, ``False`` si un autre l'est.

    Rend ``None`` quand aucun tour n'a produit de vote exploitable : c'est
    « non mesure », a ne pas confondre avec « rate ».
    """
    usable = [p for p in picks if p is not None]
    if not usable:
        return None
    counts: dict[str, int] = {}
    for pick in usable:
        counts[pick] = counts.get(pick, 0) + 1
    best = max(counts.values())
    winners = [key for key, count in counts.items() if count == best]
    return len(winners) == 1 and winners[0] == target


# --------------------------------------------------------------------------
# Generation d'une paire
# --------------------------------------------------------------------------

@dataclass
class Record:
    """Une generation et ses mesures. Une ligne du corpus."""

    pair_id: str
    split: str
    polarity: str
    node_pk: int
    family: str
    depth: int
    is_leaf: bool
    scenario_path: str
    lang: str
    node_key: str
    text: str
    completion_tokens: int
    finish_reason: str
    attempts: int
    examples: list[str] = field(default_factory=list)
    # Verdict du controle a distracteurs difficiles (mode opt-in). ``None``
    # quand le mode est inactif ou qu'aucun tour difficile n'a rendu de lettre.
    roundtrip_hard: Optional[bool] = None

    def example_overlap(self, min_len: int = B.EXAMPLE_MIN_LEN) -> bool:
        """Vrai si le texte rendu contient un champ exemple du noeud.

        C'est la mesure anti-circularite du corpus produit : la propriete est
        verifiee sur la SORTIE, pas deduite de la conception du prompt.
        """
        return any(len(e) >= min_len and e in self.text for e in self.examples)


def generate_one(pair: B.Pair, texts: dict, teacher: Teacher, *, lang: str,
                 rng: random.Random, votes: int = DEFAULT_VOTES,
                 distractors: int = DEFAULT_DISTRACTORS,
                 max_tokens: int = DEFAULT_MAX_TOKENS,
                 min_tokens: int = MIN_COMPLETION_TOKENS,
                 retries: int = DEFAULT_RETRIES,
                 hard_peers: Optional[dict] = None) -> tuple[Record, Optional[bool], list[Optional[str]]]:
    """Genere le texte d'une paire, puis le fait reclasser par le meme maitre.

    Rend ``(record, verdict_aller_retour, votes_bruts)``. Le verdict est ``None``
    si aucun tour de vote n'a rendu de lettre exploitable.

    ``min_tokens`` est un **declencheur de regeneration**, pas une garantie :
    quand les ``retries`` sont epuises, le texte court est tout de meme
    **accepte** et entre dans le corpus. Ces cas sont rendus visibles par
    ``n_below_floor`` dans le rapport -- ``n_empty`` ne les compte pas, un
    texte court n'etant pas un texte vide.

    Avec ``hard_peers`` (mode mesure, opt-in), chaque tour pose **deux**
    questions : la question difficile (distracteurs tires d'abord parmi les
    pairs difficiles) puis la question aleatoire (distracteurs **exclus** de
    ces pairs). Le verdict rendu reste celui de la question aleatoire — la
    semantique du corpus ne change pas ; le verdict difficile est porte par
    ``record.roundtrip_hard``. La consommation de ``rng`` differe du mode par
    defaut : deux run a ``seed`` egale, un par mode, ne tirent pas les memes
    distracteurs.
    """
    prompt = B.render_prompt(pair, texts, lang=lang)
    reply = teacher.complete(prompt, max_tokens=max_tokens, temperature=0.8)
    attempts = 1
    while (not reply.text or reply.completion_tokens < min_tokens) and attempts <= retries:
        reply = teacher.complete(prompt, max_tokens=max_tokens, temperature=0.8)
        attempts += 1

    key = node_key(pair)
    title, definition, examples = texts["nodes"][key][lang]
    record = Record(
        pair_id=pair.pair_id, split=pair.split, polarity=pair.polarity,
        node_pk=pair.node_pk, family=pair.family, depth=pair.depth,
        is_leaf=pair.is_leaf, scenario_path=pair.scenario_path, lang=lang,
        node_key=key, text=reply.text, completion_tokens=reply.completion_tokens,
        finish_reason=reply.finish_reason, attempts=attempts,
        examples=[e for e in examples if e],
    )
    if not reply.text:
        return record, None, []

    keys = list(texts["nodes"])
    hard_set = frozenset(hard_peers.get(key, [])) if hard_peers is not None else None

    def ask(distractor_set: Sequence[str]) -> Optional[str]:
        candidates = [key] + list(distractor_set)
        rng.shuffle(candidates)
        answer = teacher.complete(
            build_choice_question(reply.text, candidates, texts, lang),
            max_tokens=400, temperature=0.0).text
        return parse_choice(answer, candidates)

    picks: list[Optional[str]] = []
    hard_picks: list[Optional[str]] = []
    for _ in range(votes):
        if hard_peers is None:
            picks.append(ask(pick_distractors(key, keys, distractors, rng)))
        else:
            hard_picks.append(
                ask(pick_distractors(key, keys, distractors, rng, hard_peers=hard_peers)))
            picks.append(
                ask(pick_distractors(key, keys, distractors, rng, exclude=hard_set)))
    if hard_peers is not None:
        record.roundtrip_hard = majority(hard_picks, key)
    return record, majority(picks, key), picks


# --------------------------------------------------------------------------
# Corpus et rapport
# --------------------------------------------------------------------------

def load_pairs(split: str, phase2_dir: Path = PHASE2_DIR) -> list[B.Pair]:
    """Relit les paires produites par la tranche A, dans l'ordre du CSV."""
    path = Path(phase2_dir) / f"{split}.csv"
    pairs = []
    with open(path, encoding="utf-8", newline="") as handle:
        for row in csv.DictReader(handle):
            pairs.append(B.Pair(
                pair_id=row["pair_id"], split=row["split"], polarity=row["polarity"],
                node_pk=int(row["node_pk"]), family=row["family"],
                depth=int(row["depth"]), is_leaf=bool(int(row["is_leaf"])),
                scenario_path=row["scenario_path"]))
    return pairs


def stratified_sample(pairs: Sequence[B.Pair], limit: int, rng: random.Random) -> list[B.Pair]:
    """``limit`` paires en round-robin sur les familles, puis par profondeur.

    Un echantillon tire a plat sur-represente les grandes familles ; le
    round-robin garantit que chaque famille est touchee avant qu'une deuxieme
    paire n'en vienne.
    """
    if limit >= len(pairs):
        return list(pairs)
    buckets: dict[str, list[B.Pair]] = {}
    for pair in pairs:
        buckets.setdefault(pair.family, []).append(pair)
    for bucket in buckets.values():
        rng.shuffle(bucket)
    ordered = sorted(buckets)
    sample: list[B.Pair] = []
    index = 0
    while len(sample) < limit:
        family = ordered[index % len(ordered)]
        if buckets[family]:
            sample.append(buckets[family].pop())
        index += 1
        if index > limit * len(ordered) + len(ordered):
            break
    return sample


def summarise(records: Sequence[Record], verdicts: Sequence[Optional[bool]], *,
              min_tokens: int = MIN_COMPLETION_TOKENS) -> dict:
    """Metriques du run. Un verdict ``None`` est compte comme non mesure.

    Deux populations coexistent, et les denominateurs le disent :

    * ``n_pairs`` et ``by_family[<famille>]["n"]`` comptent **toutes** les
      paires, y compris celles dont la generation a echoue (``n_empty``) ;
    * ``mean_completion_tokens`` et ``example_overlap`` ne portent que sur les
      paires **generees** (``n_generated``) : un texte vide n'a pas de longueur
      ni de recouvrement a moyenner, l'inclure comme un zero fausserait les
      deux.

    ``n_below_floor`` compte les paires **generees mais restees sous**
    ``min_tokens`` : le plancher est un declencheur de regeneration, pas une
    garantie, et un run dont les ``retries`` s'epuisent accepte le texte court.
    ``n_empty`` ne les voit pas -- un texte court n'est pas un texte vide --
    donc un rapport qui ne publierait que ``n_empty`` laisserait croire que
    tout ce qui a ete genere respecte le plancher.
    """
    generated = [r for r in records if r.text]
    below_floor = [r for r in generated if r.completion_tokens < min_tokens]
    voted = [v for v in verdicts if v is not None]
    hard_voted = [r.roundtrip_hard for r in records if r.roundtrip_hard is not None]
    by_family: dict[str, dict[str, int]] = {}
    for record, verdict in zip(records, verdicts):
        cell = by_family.setdefault(record.family, {"n": 0, "hit": 0, "measured": 0})
        cell["n"] += 1
        if verdict is not None:
            cell["measured"] += 1
            cell["hit"] += int(verdict)
    return {
        "n_pairs": len(records),
        "n_generated": len(generated),
        "n_empty": len(records) - len(generated),
        "n_below_floor": len(below_floor),
        "below_floor_pairs": [r.pair_id for r in below_floor],
        "n_regenerated": sum(1 for r in records if r.attempts > 1),
        "mean_completion_tokens": (
            round(sum(r.completion_tokens for r in generated) / len(generated), 1)
            if generated else 0.0),
        "example_overlap": sum(1 for r in generated if r.example_overlap()),
        "roundtrip_measured": len(voted),
        "roundtrip_hits": sum(1 for v in voted if v),
        "roundtrip_rate": (round(sum(1 for v in voted if v) / len(voted), 4) if voted else None),
        # Deuxieme taux, uniquement mesure en mode --hard-distractors : les
        # MEMES textes, reclasses parmi des distracteurs difficiles. L'ecart
        # entre les deux taux est la discrimination fine que le tir aleatoire
        # ne mesure pas (~2,8 % de chances d'attraper un noeud difficile).
        "roundtrip_hard_measured": len(hard_voted),
        "roundtrip_hard_hits": sum(1 for v in hard_voted if v),
        "roundtrip_hard_rate": (round(sum(1 for v in hard_voted if v) / len(hard_voted), 4)
                                if hard_voted else None),
        "by_family": by_family,
    }


def run(pairs: Sequence[B.Pair], texts: dict, teacher: Teacher, *, lang: str,
        seed: int = 0, votes: int = DEFAULT_VOTES,
        distractors: int = DEFAULT_DISTRACTORS,
        max_tokens: int = DEFAULT_MAX_TOKENS,
        min_tokens: int = MIN_COMPLETION_TOKENS,
        retries: int = DEFAULT_RETRIES,
        hard_peers: Optional[dict] = None,
        checkpoint: Optional[Path] = None,
        progress: Optional[Callable[[int, int], None]] = None,
        stats: Optional[dict] = None) -> tuple[list[Record], list[Optional[bool]]]:
    """Passe chaque paire au maitre, en reprenant depuis ``checkpoint`` si fourni.

    Le checkpoint est ecrit apres **chaque** paire : le run complet des 18 887
    paires dure des heures, une coupure ne doit pas couter le deja-fait.

    La reprise **n'est pas neutre**, et ``stats`` sert a le publier. Le tirage
    des distracteurs consomme ``rng`` dans l'ordre des paires traitees ; une
    reprise repart d'un ``Random(seed)`` neuf et ne rejoue que les paires
    manquantes, donc les distracteurs des paires rejouees different de ceux
    d'un run ininterrompu a ``seed`` egal. Un rapport qui taierait la reprise
    ferait passer deux tirages distincts pour un seul.

    Si ``stats`` est fourni, il est rempli avec ``{"resumed": bool,
    "n_resumed": int, "n_todo": int}`` ; ``n_resumed`` est le nombre de paires
    deja presentes dans le checkpoint, pas le nombre de paires du run.
    """
    records: list[Record] = []
    verdicts: list[Optional[bool]] = []
    done: set[str] = set()
    if checkpoint and Path(checkpoint).exists():
        with open(checkpoint, encoding="utf-8") as handle:
            for line in handle:
                if not line.strip():
                    continue
                row = json.loads(line)
                done.add(row["pair_id"])
                verdicts.append(row.get("roundtrip"))
                records.append(_record_from_row(row))
    todo = [p for p in pairs if p.pair_id not in done]
    if stats is not None:
        stats["resumed"] = bool(records)
        stats["n_resumed"] = len(records)
        stats["n_todo"] = len(todo)
    rng = random.Random(seed)
    handle = open(checkpoint, "a", encoding="utf-8") if checkpoint else None
    try:
        for index, pair in enumerate(todo, start=1):
            record, verdict, _picks = generate_one(
                pair, texts, teacher, lang=lang, rng=rng, votes=votes,
                distractors=distractors, max_tokens=max_tokens,
                min_tokens=min_tokens, retries=retries, hard_peers=hard_peers)
            records.append(record)
            verdicts.append(verdict)
            if handle:
                handle.write(json.dumps(
                    {**asdict(record), "roundtrip": verdict,
                     "example_overlap": record.example_overlap()}, ensure_ascii=False) + "\n")
                handle.flush()
            if progress:
                progress(index, len(todo))
    finally:
        if handle:
            handle.close()
    return records, verdicts


def _record_from_row(row: dict) -> Record:
    return Record(**{k: v for k, v in row.items()
                     if k in Record.__dataclass_fields__})


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------

def _write_report(report: dict, *, report_path: Path, checkpoint: Path) -> None:
    """Ecrit le rapport et le resume console -- un seul chemin d'ecriture."""
    report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n",
                           encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("by_family", "below_floor_pairs")},
                     indent=2, ensure_ascii=False))
    if report["n_below_floor"]:
        print(f"  {report['n_below_floor']} paire(s) generee(s) sous le plancher "
              f"de {report['min_tokens']} tokens -- liste dans {report_path.name}")
    print(f"corpus  : {checkpoint}")
    print(f"rapport : {report_path}")


def rebuild_report(*, out: Path, split: str, lang: str) -> tuple[dict, Path, Path]:
    """Reconstruit un rapport depuis son checkpoint, sans appeler le maitre.

    Le rapport committe de la tranche B (``val``/``fr``) datait d'avant le
    correctif de fidelite #20137 : il ne publiait ni ``n_generated`` ni
    ``n_below_floor``, et laissait donc croire que tout texte genere respectait
    le plancher de ``min_tokens``. Le checkpoint, lui, enregistre **par paire**
    tout ce que ``summarise`` agrege -- la correction se rejoue donc sans
    modele, sans reseau, et sans refaire le run.

    Ce que le checkpoint ne porte pas est conserve **tel quel** depuis le
    rapport existant : les parametres du run (``model``, ``hub_url``, ``seed``,
    ``votes``, ``distractors``, ``max_tokens``, ``min_tokens``, ``retries``),
    le nom du checkpoint et sa duree ``seconds``. L'historique de reprise
    (``resumed``, ``n_resumed``, ``n_todo``) n'est ecrit nulle part : ces cles
    restent **absentes** et ``report_provenance`` le dit -- une valeur inventee
    vaudrait moins qu'une absence nommee.

    Rend ``(report, report_path, checkpoint)`` et n'ecrit rien.
    """
    checkpoint = out / f"{split}_{lang}.jsonl"
    report_path = out / f"report_{split}_{lang}.json"
    missing = [p.name for p in (checkpoint, report_path) if not p.is_file()]
    if missing:
        raise SystemExit(
            f"--report-only : {', '.join(missing)} introuvable(s) dans {out} -- "
            "il faut le checkpoint du run et le rapport qu'il a produit")
    rows = [json.loads(line) for line in
            checkpoint.read_text(encoding="utf-8").splitlines() if line.strip()]
    if not rows:
        raise SystemExit(f"--report-only : checkpoint vide ({checkpoint.name})")
    previous = json.loads(report_path.read_text(encoding="utf-8"))
    summary = summarise([_record_from_row(r) for r in rows],
                        [r.get("roundtrip") for r in rows],
                        min_tokens=int(previous["min_tokens"]))
    header = {k: v for k, v in previous.items()
              if k not in summary and k != "report_provenance"}
    hard = previous.get("hard_distractors")
    if hard is None:
        # Deduit, pas mesure : un run --hard-distractors laisse des verdicts
        # difficiles dans le checkpoint ; aucun verdict = le mode etait inactif.
        hard = bool(summary["roundtrip_hard_measured"])
    report = {
        **header,
        "hard_distractors": hard,
        **summary,
        "report_provenance": {
            "mode": "checkpoint-only",
            "rebuilt_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "source_checkpoint": checkpoint.name,
            "source_checkpoint_sha256": hashlib.sha256(checkpoint.read_bytes()).hexdigest(),
            "source_checkpoint_rows": len(rows),
            "summary_from": "summarise() tel que corrige par #20137",
            "reason": ("le rapport d'origine precedait ce correctif (#20081/#20137) : "
                       "il ne publiait ni n_generated ni n_below_floor"),
            "preserved_from_existing_report": sorted(header),
            "absent_not_derivable": ["resumed", "n_resumed", "n_todo"],
            "absent_not_derivable_why": (
                "l'historique de reprise n'est pas ecrit dans le checkpoint ; "
                "une reprise repart d'un tirage neuf et ne rejoue que les paires "
                "manquantes"),
        },
    }
    return report, report_path, checkpoint


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--split", default="val", choices=list(B.SPLITS))
    parser.add_argument("--lang", default="fr", choices=list(B.LANGS))
    parser.add_argument("--limit", type=int, default=0, help="0 = toutes les paires du split")
    parser.add_argument("--votes", type=int, default=DEFAULT_VOTES)
    parser.add_argument("--distractors", type=int, default=DEFAULT_DISTRACTORS)
    parser.add_argument("--max-tokens", type=int, default=DEFAULT_MAX_TOKENS)
    parser.add_argument("--min-tokens", type=int, default=MIN_COMPLETION_TOKENS)
    parser.add_argument("--retries", type=int, default=DEFAULT_RETRIES)
    parser.add_argument("--hard-distractors", action="store_true",
                        help="mesure en plus un controle a distracteurs difficiles "
                             "(freres, parent, homonymes) et publie deux taux separes")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--hub-url", default=DEFAULT_HUB_URL)
    parser.add_argument("--model", default=DEFAULT_MODEL)
    parser.add_argument("--phase2-dir", type=Path, default=PHASE2_DIR)
    parser.add_argument("--report-only", action="store_true",
                        help="ne pas appeler le maitre : reconstruire le rapport "
                             "depuis le checkpoint existant et le rapport qu'il a "
                             "produit (seuls --out/--split/--lang comptent)")
    args = parser.parse_args(argv)

    if args.report_only:
        report, report_path, checkpoint = rebuild_report(
            out=args.out, split=args.split, lang=args.lang)
        _write_report(report, report_path=report_path, checkpoint=checkpoint)
        return 0

    texts = B.load_texts()
    hard_peers = build_hard_peers(texts) if args.hard_distractors else None
    pairs = load_pairs(args.split, args.phase2_dir)
    if args.limit:
        pairs = stratified_sample(pairs, args.limit, random.Random(args.seed))
    args.out.mkdir(parents=True, exist_ok=True)
    checkpoint = args.out / f"{args.split}_{args.lang}.jsonl"

    teacher = HubTeacher(url=args.hub_url, model=args.model)
    started = time.time()

    def progress(done: int, total: int) -> None:
        if done % 10 == 0 or done == total:
            print(f"  {done}/{total} ({time.time() - started:.0f}s)", flush=True)

    resume: dict = {}
    records, verdicts = run(
        pairs, texts, teacher, lang=args.lang, seed=args.seed, votes=args.votes,
        distractors=args.distractors, max_tokens=args.max_tokens,
        min_tokens=args.min_tokens, retries=args.retries, hard_peers=hard_peers,
        checkpoint=checkpoint, progress=progress, stats=resume)

    report = {
        "model": args.model, "hub_url": args.hub_url, "split": args.split,
        "lang": args.lang, "seed": args.seed, "votes": args.votes,
        "distractors": args.distractors, "hard_distractors": args.hard_distractors,
        "max_tokens": args.max_tokens,
        "min_tokens": args.min_tokens, "retries": args.retries,
        "checkpoint": checkpoint.name,
        "seconds": round(time.time() - started, 1),
        **resume,
        **summarise(records, verdicts, min_tokens=args.min_tokens),
    }
    report_path = args.out / f"report_{args.split}_{args.lang}.json"
    _write_report(report, report_path=report_path, checkpoint=checkpoint)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
