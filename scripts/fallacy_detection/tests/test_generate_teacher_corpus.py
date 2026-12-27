#!/usr/bin/env python3
"""Tests de l'organe de generation enseignant (tranche B, EPIC #10355, #17578).

Tout tourne **sans reseau** : le maitre est injecte (``FakeTeacher``) et rend les
reponses preparees par le test. Le dernier bloc relit les vraies paires du depot
et confronte leur compte au manifeste de la tranche A — il ne rend aucune
generation, donc il reste executable en CI.
"""
from __future__ import annotations

import json
import subprocess
import sys
import urllib.request
from pathlib import Path

import pytest

_SCRIPTS = Path(__file__).resolve().parents[2]
if str(_SCRIPTS) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS))

from fallacy_detection import cartesian_dataset_builder as B  # noqa: E402
from fallacy_detection import generate_teacher_corpus as G  # noqa: E402

REPO = Path(__file__).resolve().parents[3]
PHASE2 = REPO / "MyIA.AI.Notebooks/GenAI/FallacyDetection/data/phase2"
MANIFEST = PHASE2 / "manifest.json"


# --------------------------------------------------------------------------
# Donnees synthetiques
# --------------------------------------------------------------------------

def _texts() -> dict:
    """Mini-index de textes : 4 noeuds (2 sophismes, 2 vertus) et 1 scenario."""
    nodes = {
        "F1": {"fr": ("Sophisme A", "Definition du sophisme A.", ["un exemple assez long pour compter"]),
               "en": ("Fallacy A", "Definition of fallacy A.", ["an example long enough to count here"])},
        "F2": {"fr": ("Sophisme B", "Definition du sophisme B.", []),
               "en": ("Fallacy B", "Definition of fallacy B.", [])},
        "F3": {"fr": ("Sophisme C", "Definition du sophisme C.", []),
               "en": ("Fallacy C", "Definition of fallacy C.", [])},
        "V1": {"fr": ("Vertu A", "Definition de la vertu A.", ["un exemple de vertu assez long"]),
               "en": ("Virtue A", "Definition of virtue A.", ["an example of virtue long enough"])},
        "V2": {"fr": ("Vertu B", "Definition de la vertu B.", []),
               "en": ("Virtue B", "Definition of virtue B.", [])},
    }
    scenario = {
        "path": "scen/001.csv",
        "title": "Titre EN", "smoothTalker": "Le baratineur EN", "drawer": "Le piocheur EN",
        "context": "Contexte EN", "issue": "Enjeu EN",
        "titre": "Titre FR", "baratineur": "Le baratineur", "piocheur": "Le piocheur",
        "contexte": "Contexte FR", "enjeu": "Enjeu FR",
    }
    return {"nodes": nodes, "scenarios": {scenario["path"]: scenario}}


def _pair(polarity: str = "fallacy", node_pk: int = 1) -> B.Pair:
    return B.Pair(pair_id="val-F1-1", split="val", polarity=polarity, node_pk=node_pk,
                  family="Fam", depth=2, is_leaf=True, scenario_path="scen/001.csv")


class FakeTeacher:
    """Maitre scriptable : rend les reponses preparees, dans l'ordre, et les trace."""

    def __init__(self, script):
        self.script = list(script)
        self.calls: list[tuple[str, float]] = []

    def complete(self, prompt: str, *, max_tokens: int = 0, temperature: float = 0.0) -> G.Reply:
        self.calls.append((prompt, temperature))
        if not self.script:
            raise AssertionError("FakeTeacher a court de reponses preparees")
        item = self.script.pop(0)
        return item(prompt) if callable(item) else item


def _reply(text: str, tokens: int = 60) -> G.Reply:
    return G.Reply(text=text, completion_tokens=tokens, finish_reason="stop")


def _oracle(title: str):
    """Vote la lettre du candidat portant ``title``, quel que soit le melange.

    Les candidats sont melanges par ``rng`` a chaque tour : la lettre d'un noeud
    change d'un tour a l'autre. Un test qui rendrait une lettre fixe mesurerait
    la loterie du melange, pas le vote.
    """
    def answer(prompt: str) -> G.Reply:
        for line in prompt.splitlines():
            if len(line) > 3 and line[1] == "." and line[3:].startswith(title + " :"):
                return _reply(line[0], tokens=3)
        raise AssertionError(f"candidat {title!r} absent de la question de vote")
    return answer


# --------------------------------------------------------------------------
# Mecanique du controle
# --------------------------------------------------------------------------

def test_parse_choice_resolves_letter_and_ignores_noise():
    candidates = ["F7", "F9", "F3"]
    assert G.parse_choice("B", candidates) == "F9"
    assert G.parse_choice("b.", candidates) == "F9"
    assert G.parse_choice("Je choisis la reponse C", candidates) == "F3"
    assert G.parse_choice("La reponse est A", candidates) == "F7"


def test_parse_choice_rend_none_sans_lettre_exploitable():
    assert G.parse_choice("aucune idee", ["F1", "F2"]) is None
    assert G.parse_choice("Je ne sais pas", ["F1", "F2"]) is None
    assert G.parse_choice("", ["F1", "F2"]) is None
    # « F » est une lettre, mais aucun 6e candidat n'existe : rien a resoudre.
    assert G.parse_choice("F", ["F1", "F2"]) is None


def test_parse_choice_ne_lit_pas_un_mot_courant_comme_un_vote():
    """Defaut mesure a l'ecriture du module : le balayage caractere par caractere
    lisait l'article « La » et le mot « a » comme un vote pour le candidat A."""
    assert G.parse_choice("La description ne correspond a aucune option",
                          ["F1", "F2"]) is None
    assert G.parse_choice("a", ["F1", "F2"]) is None
    # ...mais la lettre majuscule isolee, elle, est bien un vote.
    assert G.parse_choice("A", ["F1", "F2"]) == "F1"


def test_parse_choice_suit_un_marqueur_explicite():
    assert G.parse_choice("reponse : B", ["F7", "F9", "F3"]) == "F9"
    assert G.parse_choice("Option C", ["F7", "F9", "F3"]) == "F3"
    assert G.parse_choice("Reponse: C.", ["F7", "F9", "F3"]) == "F3"


def test_parse_choice_ignore_une_lettre_hors_candidats():
    # 'D' existe dans l'alphabet mais il n'y a que 3 candidats : on ne doit pas
    # retomber sur un index inexistant.
    assert G.parse_choice("D", ["F1", "F2", "F3"]) is None
    assert G.parse_choice("reponse : D", ["F1", "F2", "F3"]) is None


def test_majority_tranche_et_distingue_non_mesure():
    target = "F1"
    assert G.majority(["F1", "F1", "F2"], target) is True
    assert G.majority(["F2", "F2", "F1"], target) is False
    # Egalite parfaite entre la cible et un autre noeud : aucun gagnant unique,
    # donc pas de majorite pour la cible (compte comme rate, jamais comme succes).
    assert G.majority(["F1", "F2"], target) is False
    # Aucun tour exploitable : NON MESURE, pas « rate ».
    assert G.majority([None, None], target) is None
    # Un seul tour exploitable fait foi (les None ne votent pas).
    assert G.majority([None, "F1"], target) is True


def test_pick_distractors_respecte_la_polarite_et_exclut_la_cible():
    import random
    keys = ["F1", "F2", "F3", "F4", "V1", "V2"]
    picked = G.pick_distractors("F1", keys, 2, random.Random(0))
    assert len(picked) == 2
    assert all(k.startswith("F") for k in picked), picked
    assert "F1" not in picked


def test_pick_distractors_refuse_quand_la_polarite_est_trop_pauvre():
    import random
    with pytest.raises(ValueError):
        G.pick_distractors("F1", ["F1", "F2", "V1"], 3, random.Random(0))


# --------------------------------------------------------------------------
# Distracteurs difficiles (revue amont 2026-10-21, point 2)
# --------------------------------------------------------------------------

def _taxonomy():
    """Mini-taxonomie synthetique : freres, parent, cousin, homonyme, vertu.

    ``F1`` (``1.1``) et ``F2`` (``1.2``) sont freres ; ``F3`` (``1``) est leur
    parent ; ``F4`` (``2.1``) est un cousin (famille distincte) ; ``F5`` (``3``)
    porte le meme titre FR que ``F1`` (homonyme) ; ``V1`` est une vertu.
    """
    fallacies = [
        B.Node("fallacy", 3, "1", 0, "Famille 1", False),
        B.Node("fallacy", 1, "1.1", 1, "Famille 1", True),
        B.Node("fallacy", 2, "1.2", 1, "Famille 1", True),
        B.Node("fallacy", 4, "2.1", 1, "Famille 2", True),
        B.Node("fallacy", 5, "3", 0, "Famille 3", True),
    ]
    virtues = [B.Node("virtue", 1, "1.1", 1, "Vertus", True)]
    return fallacies, virtues


def _hard_texts():
    nodes = {}
    titles = {"F1": "Homonyme", "F2": "Sophisme B", "F3": "Sophisme parent",
              "F4": "Sophisme cousin", "F5": "Homonyme", "V1": "Vertu A"}
    for key, title in titles.items():
        nodes[key] = {"fr": (title, f"Definition de {title}.", []),
                      "en": (title, f"Definition of {title}.", [])}
    return {"nodes": nodes, "scenarios": {}}


def test_build_hard_peers_derive_freres_parent_et_homonymes_sans_colonne_editoriale():
    fallacies, virtues = _taxonomy()
    hard = G.build_hard_peers(_hard_texts(), fallacies, virtues)
    # Frere (meme parent), parent (noeud 1), homonyme (titre FR partage).
    assert "F2" in hard["F1"] and "F3" in hard["F1"] and "F5" in hard["F1"]
    # Le cousin d'une autre famille n'est pas difficile, la vertu non plus
    # (polarite respectee), et la cle n'est jamais son propre pair.
    assert "F4" not in hard["F1"] and "V1" not in hard["F1"] and "F1" not in hard["F1"]
    # Symetrie frere/frere et parent pointe vers ses enfants.
    assert "F1" in hard["F2"] and "F2" in hard["F3"]


def test_pick_distractors_tire_les_difficiles_d_abord_puis_complete():
    import random
    keys = ["F1", "F2", "F3", "F4", "F5", "F6"]
    hard_peers = {"F1": ["F2", "F3"]}
    picked = G.pick_distractors("F1", keys, 4, random.Random(0), hard_peers=hard_peers)
    assert len(picked) == 4
    # Les deux difficiles sont pris, le reste complete au hasard.
    assert "F2" in picked and "F3" in picked
    # Moins de difficiles que k : completion aleatoire, jamais de doublon.
    short = G.pick_distractors("F1", keys, 5, random.Random(0), hard_peers={"F1": ["F2"]})
    assert short.count("F2") == 1 and len(short) == 5
    # exclude retire les difficiles du tirage aleatoire (controle propre).
    clean = G.pick_distractors("F1", keys, 3, random.Random(0), exclude={"F2", "F3"})
    assert "F2" not in clean and "F3" not in clean and len(clean) == 3


def test_pick_distractors_sans_hard_peers_garde_le_tirage_historique():
    """Le defaut ne doit pas deriver : memes ``rng``, memes distracteurs qu'avant."""
    import random
    keys = ["F1", "F2", "F3", "F4", "F5", "F6"]
    via_function = G.pick_distractors("F1", keys, 3, random.Random(42))
    direct = random.Random(42).sample([k for k in keys if k != "F1"], 3)
    assert via_function == direct


def test_generate_one_mesure_deux_controles_aux_distracteurs_difficiles():
    """En mode difficile : une question a pairs difficiles, une question aleatoire
    propre, sur le MEME texte. Le verdict du corpus reste celui de l'aleatoire ;
    le verdict difficile vit dans ``record.roundtrip_hard``."""
    import random
    texts = _texts()
    texts["nodes"]["F4"] = {"fr": ("Sophisme D", "Definition du sophisme D.", []),
                            "en": ("Fallacy D", "Definition of fallacy D.", [])}
    # F2 (Sophisme B) est declare difficile pour F1 ; F3/F4 ne le sont pas.
    hard_peers = {"F1": ["F2"], "F2": [], "F3": [], "F4": []}
    teacher = FakeTeacher([
        _reply("Un texte genere pour le sophisme A, en deux phrases.", tokens=60),
        _oracle("Sophisme B"),   # question difficile : le vote va au pair
        _oracle("Sophisme A"),   # question aleatoire : le vote revient a la cible
    ])
    record, verdict, picks = G.generate_one(
        _pair(), texts, teacher, lang="fr", rng=random.Random(0),
        votes=1, distractors=2, hard_peers=hard_peers)
    assert verdict is True and picks == ["F1"]        # porte par la question aleatoire
    assert record.roundtrip_hard is False             # mesure par la question difficile
    assert len(teacher.calls) == 3                    # generation + deux questions
    hard_question, clean_question = teacher.calls[1][0], teacher.calls[2][0]
    assert "Sophisme B" in hard_question              # le pair difficile y figure
    assert "Sophisme B" not in clean_question         # et jamais dans l'aleatoire
    assert "Sophisme A" in clean_question             # la cible, elle, y est


def test_generate_one_sans_hard_peers_ne_pose_qu_une_question():
    """Defaut inchange : un seul passage de vote par tour, ``roundtrip_hard`` None."""
    import random
    teacher = FakeTeacher([
        _reply("Un texte conforme, assez long pour porter les phrases.", tokens=63),
        _oracle("Sophisme A"),
    ])
    record, verdict, _picks = G.generate_one(
        _pair(), _texts(), teacher, lang="fr", rng=random.Random(0),
        votes=1, distractors=1)
    assert len(teacher.calls) == 2
    assert record.roundtrip_hard is None


def test_summarise_publie_deux_taux_separes():
    _t, records = _records_and_verdicts()
    records[0].roundtrip_hard = True
    records[1].roundtrip_hard = False
    summary = G.summarise(records, [True, False, None])
    # Les deux controles portent les memes textes : deux taux, deux denominateurs.
    assert summary["roundtrip_rate"] == 0.5
    assert summary["roundtrip_hard_measured"] == 2
    assert summary["roundtrip_hard_hits"] == 1
    assert summary["roundtrip_hard_rate"] == 0.5
    # Sans mode difficile (tout None) : non mesure, pas un taux nul.
    plain = G.summarise(_records_and_verdicts()[1], [True, False, None])
    assert plain["roundtrip_hard_measured"] == 0 and plain["roundtrip_hard_rate"] is None


def test_run_porte_le_verdict_difficile_dans_le_checkpoint(tmp_path):
    import random
    texts = _texts()
    hard_peers = {"F1": ["F2"], "F2": [], "F3": []}
    checkpoint = tmp_path / "val_fr.jsonl"
    teacher = FakeTeacher([
        _reply("Un texte en deux phrases.", 60),
        _oracle("Sophisme B"), _oracle("Sophisme A"),
    ])
    records, verdicts = G.run([_pair()], texts, teacher, lang="fr", seed=0, votes=1,
                              distractors=1, hard_peers=hard_peers, checkpoint=checkpoint)
    assert verdicts == [True] and records[0].roundtrip_hard is False
    row = json.loads(checkpoint.read_text(encoding="utf-8").strip().splitlines()[0])
    assert row["roundtrip"] is True and row["roundtrip_hard"] is False
    summary = G.summarise(records, verdicts)
    assert summary["roundtrip_hard_rate"] == 0.0


def test_build_choice_question_porte_le_texte_les_candidats_et_la_consigne():
    texts = _texts()
    question = G.build_choice_question("Le texte genere.", ["F1", "F2"], texts, "fr")
    assert "Le texte genere." in question
    assert "Sophisme A" in question and "Sophisme B" in question
    assert "A. " in question and "B. " in question
    assert "uniquement par la lettre" in question
    # La definition du noeud est transmise (le controle doit discriminer sur elle).
    assert "Definition du sophisme A." in question


def test_build_choice_question_fr_reste_octet_pour_octet_celle_du_corpus_committe():
    # Le corpus committe (data/teacher/val_fr.jsonl) a ete reclasse par cette
    # question exacte : la changer rendrait les mesures FR incomparables.
    question = G.build_choice_question("Le texte genere.", ["F1", "F2"], _texts(), "fr")
    assert question == (
        "Voici un texte :\n\nLe texte genere.\n\n"
        "Quel sophisme/caractere argumentatif illustre-t-il le mieux ?\n"
        "A. Sophisme A : Definition du sophisme A.\n"
        "B. Sophisme B : Definition du sophisme B."
        "\n\nReponds uniquement par la lettre."
    )


def test_build_choice_question_en_ne_melange_plus_les_langues():
    # Avant le correctif, --lang en posait une question francaise sur des
    # candidats anglais (ecart n.1 de la proposition EPITA, #10355).
    question = G.build_choice_question("The generated text.", ["F1", "V1"], _texts(), "en")
    assert question == (
        "Here is a text:\n\nThe generated text.\n\n"
        "Which fallacy or argumentative virtue does it illustrate best?\n"
        "A. Fallacy A: Definition of fallacy A.\n"
        "B. Virtue A: Definition of virtue A."
        "\n\nAnswer with the letter only."
    )
    for french in ("Voici", "Quel sophisme", "Reponds"):
        assert french not in question


def test_build_choice_question_autre_langue_recoit_le_cadre_anglais():
    # Les langues sans cadre propre suivent la convention de render_prompt :
    # consigne en anglais, candidats dans la langue du corpus.
    texts = _texts()
    for key, title in (("F1", "Ошибка A"), ("F2", "Ошибка B")):
        texts["nodes"][key]["ru"] = (title, "Определение.", [])
    question = G.build_choice_question("Текст.", ["F1", "F2"], texts, "ru")
    assert question.startswith("Here is a text:\n\nТекст.\n\n")
    assert "A. Ошибка A: Определение." in question
    assert question.endswith("Answer with the letter only.")


def test_toute_langue_du_perimetre_a_un_cadre_coherent():
    # Aucune langue autre que le francais ne doit recevoir le cadre francais.
    for lang in B.LANGS:
        intro = G._CHOICE_FRAMES.get(lang, G._CHOICE_FRAMES["en"])[0]
        assert (intro == "Voici un texte :") == (lang == "fr"), lang


def test_reponse_a_la_consigne_anglaise_est_lue():
    # La consigne anglaise appelle « B » ou « Answer: B » : les deux passes de
    # parse_choice les lisent deja.
    assert G.parse_choice("B", ["F1", "F2"]) == "F2"
    assert G.parse_choice("Answer: A", ["F1", "F2"]) == "F1"


# --------------------------------------------------------------------------
# Mesure anti-circularite (sur la SORTIE)
# --------------------------------------------------------------------------

def test_example_overlap_est_mesure_sur_la_sortie():
    record = G.Record(
        pair_id="p", split="val", polarity="fallacy", node_pk=1, family="Fam", depth=1,
        is_leaf=True, scenario_path="s", lang="fr", node_key="F1",
        text="Un texte qui reprend un exemple assez long pour compter, mot pour mot.",
        completion_tokens=40, finish_reason="stop", attempts=1,
        examples=["un exemple assez long pour compter"])
    assert record.example_overlap() is True


def test_example_overlap_ignore_les_exemples_courts():
    """Un exemple sous ``EXAMPLE_MIN_LEN`` est trop court pour etre une recopie."""
    record = G.Record(
        pair_id="p", split="val", polarity="fallacy", node_pk=1, family="Fam", depth=1,
        is_leaf=True, scenario_path="s", lang="fr", node_key="F1",
        text="Un texte quelconque.", completion_tokens=40, finish_reason="stop",
        attempts=1, examples=["court"])
    assert len("court") < B.EXAMPLE_MIN_LEN
    assert record.example_overlap() is False


# --------------------------------------------------------------------------
# Generation d'une paire
# --------------------------------------------------------------------------

def test_generate_one_regenere_une_sortie_sous_le_plancher():
    """14 tokens ne portent pas les 2-4 phrases demandees : on regenere, on ne jette pas."""
    texts = _texts()
    teacher = FakeTeacher([
        _reply("Trop court.", tokens=14),
        _reply("Un texte complet, en deux ou trois phrases, qui porte le sophisme.", tokens=70),
        _oracle("Sophisme A"),
    ])
    record, verdict, picks = G.generate_one(
        _pair(), texts, teacher, lang="fr", rng=__import__("random").Random(0),
        votes=1, distractors=1, min_tokens=25)
    assert record.attempts == 2
    assert record.completion_tokens == 70
    assert verdict is True
    assert len(picks) == 1


def test_generate_one_ne_regenere_pas_une_sortie_conforme():
    texts = _texts()
    teacher = FakeTeacher([
        _reply("Un texte conforme, assez long pour porter les phrases demandees.", tokens=63),
        _oracle("Sophisme A"),
    ])
    record, verdict, _picks = G.generate_one(
        _pair(), texts, teacher, lang="fr", rng=__import__("random").Random(0),
        votes=1, distractors=1)
    assert record.attempts == 1
    assert verdict is True


def test_generate_one_accepte_un_texte_sous_le_plancher_quand_les_retries_sont_epuises():
    """Le plancher est un declencheur de regeneration, pas une garantie (R1, #17578).

    Deux tirages courts et les retries epuises : le texte court **entre** dans le
    corpus, et ``attempts`` montre que la regeneration a bien ete tentee. C'est ce
    cas que ``n_below_floor`` doit rendre visible -- ``n_empty`` ne le voit pas.
    """
    import random
    texts = _texts()
    teacher = FakeTeacher([
        _reply("Court.", tokens=4), _reply("Court.", tokens=4),
        _oracle("Sophisme A"),
    ])
    record, verdict, _picks = G.generate_one(
        _pair(), texts, teacher, lang="fr", rng=random.Random(0),
        votes=1, distractors=1, min_tokens=25, retries=1)
    assert record.text == "Court."
    assert record.completion_tokens == 4
    assert record.attempts == 2        # la regeneration a bien eu lieu
    assert verdict is True             # le texte court est tout de meme vote


def test_generate_one_rend_non_mesure_si_la_generation_est_vide():
    texts = _texts()
    teacher = FakeTeacher([_reply("", tokens=0)] * 3)
    record, verdict, picks = G.generate_one(
        _pair(), texts, teacher, lang="fr", rng=__import__("random").Random(0),
        votes=2, distractors=1, retries=2)
    assert record.text == ""
    assert verdict is None
    assert picks == []
    # Les tours de vote ne sont pas consommes quand il n'y a rien a voter.
    assert len(teacher.script) == 0


def test_generate_one_vote_majoritaire_sur_plusieurs_tours():
    """Le verdict est la majorite : 2 tours sur 3 reviennent a la cible."""
    import random
    texts = _texts()
    teacher = FakeTeacher([
        _reply("Le sophisme A, en deux phrases.", tokens=60),
        _oracle("Sophisme A"), _oracle("Sophisme A"), _oracle("Sophisme B"),
    ])
    record, verdict, picks = G.generate_one(
        _pair("fallacy", 1), texts, teacher, lang="fr", rng=random.Random(0),
        votes=3, distractors=2)
    assert verdict is True
    assert picks.count("F1") == 2
    assert record.node_key == "F1"


def test_generate_one_perd_le_vote_si_la_majorite_va_ailleurs():
    """Deux tours sur trois vers un voisin : la cible n'est pas majoritaire."""
    import random
    texts = _texts()
    teacher = FakeTeacher([
        _reply("Un texte qui ressemble au voisin, en deux phrases.", tokens=60),
        _oracle("Sophisme B"), _oracle("Sophisme B"), _oracle("Sophisme A"),
    ])
    _record, verdict, picks = G.generate_one(
        _pair("fallacy", 1), texts, teacher, lang="fr", rng=random.Random(0),
        votes=3, distractors=2)
    assert verdict is False
    assert picks.count("F1") == 1


def test_generate_one_suit_la_polarite_de_la_vertu():
    """Une vertu se reclasser parmi des vertus, jamais parmi des sophismes."""
    import random
    texts = _texts()
    teacher = FakeTeacher([
        _reply("Une vertu en deux phrases, portee par le piocheur.", 60),
        _oracle("Vertu A"), _oracle("Vertu A"),
    ])
    record, verdict, _picks = G.generate_one(
        _pair("virtue", 1), texts, teacher, lang="fr", rng=random.Random(1),
        votes=2, distractors=1)
    assert record.node_key == "V1"
    assert verdict is True
    # Les questions de vote ne doivent proposer que des vertus.
    question = teacher.calls[1][0]
    assert "Vertu A" in question and "Vertu B" in question
    assert "Sophisme A" not in question


# --------------------------------------------------------------------------
# Echantillonnage, resume, reprise
# --------------------------------------------------------------------------

def test_stratified_sample_couvre_les_familles_avant_de_doubler():
    """Le round-robin touche chaque famille avant d'en reprendre une deuxieme fois."""
    import random
    pairs = [B.Pair(f"p{i}", "val", "fallacy", i, fam, 1, True, "s")
             for i, fam in enumerate(["A", "A", "A", "B", "B", "C"], start=1)]
    sample = G.stratified_sample(pairs, 3, random.Random(0))
    assert sorted(p.family for p in sample) == ["A", "B", "C"]


def test_stratified_sample_rend_tout_si_la_limite_depasse():
    import random
    pairs = [B.Pair(f"p{i}", "val", "fallacy", i, "A", 1, True, "s") for i in range(3)]
    assert len(G.stratified_sample(pairs, 10, random.Random(0))) == 3


def _records_and_verdicts():
    texts = _texts()
    def make(pair_id, family, text, examples):
        return G.Record(pair_id=pair_id, split="val", polarity="fallacy", node_pk=1,
                        family=family, depth=1, is_leaf=True, scenario_path="s",
                        lang="fr", node_key="F1", text=text, completion_tokens=50,
                        finish_reason="stop", attempts=1, examples=examples)
    records = [
        make("p1", "A", "Un texte propre.", []),
        make("p2", "A", "Un texte qui recopie un exemple assez long pour compter ici.",
             ["un exemple assez long pour compter"]),
        make("p3", "B", "", []),
    ]
    return texts, records


def test_summarise_compte_les_vides_le_recouvrement_et_le_non_mesure():
    _texts, records = _records_and_verdicts()
    summary = G.summarise(records, [True, False, None])
    assert summary["n_pairs"] == 3
    assert summary["n_empty"] == 1
    assert summary["example_overlap"] == 1
    assert summary["roundtrip_measured"] == 2      # le verdict None ne vote pas
    assert summary["roundtrip_hits"] == 1
    assert summary["roundtrip_rate"] == 0.5
    assert summary["by_family"]["A"] == {"n": 2, "hit": 1, "measured": 2}
    assert summary["by_family"]["B"]["measured"] == 0


def test_summarise_nomme_les_denominateurs_et_publie_le_plancher():
    """R1/R4 (#17578) : le plancher se publie, les moyennes nomment leur population.

    ``n_pairs`` et ``by_family`` comptent les 3 paires ; ``mean_completion_tokens``
    et ``example_overlap`` ne portent que sur les 2 **generees** -- un texte vide
    n'a ni longueur ni recouvrement a moyenner.
    """
    _texts, records = _records_and_verdicts()
    records[1].completion_tokens = 8          # genere, mais sous le plancher
    summary = G.summarise(records, [True, False, None], min_tokens=25)
    assert summary["n_pairs"] == 3
    assert summary["n_generated"] == 2
    assert summary["n_below_floor"] == 1
    assert summary["below_floor_pairs"] == ["p2"]
    # La moyenne porte sur les 2 generees (50 et 8), pas sur les 3 paires.
    assert summary["mean_completion_tokens"] == 29.0
    assert summary["example_overlap"] == 1
    # Le plancher par defaut est celui du module : 8 < 25 y est compte aussi.
    assert G.summarise(records, [True, False, None])["n_below_floor"] == 1


def test_run_ecrit_un_checkpoint_et_reprend_sans_refaire(tmp_path):
    import random
    texts = _texts()
    pairs = [_pair("fallacy", 1)]
    checkpoint = tmp_path / "val_fr.jsonl"

    first = FakeTeacher([_reply("Un texte en deux phrases.", 60), _oracle("Sophisme A")])
    records, verdicts = G.run(pairs, texts, first, lang="fr", seed=0, votes=1,
                              distractors=1, checkpoint=checkpoint)
    assert len(records) == 1 and verdicts == [True]
    assert checkpoint.exists()
    lines = checkpoint.read_text(encoding="utf-8").strip().splitlines()
    assert len(lines) == 1
    assert json.loads(lines[0])["pair_id"] == "val-F1-1"

    # Reprise : la paire deja faite ne rappelle pas le maitre.
    second = FakeTeacher([])
    records2, verdicts2 = G.run(pairs, texts, second, lang="fr", seed=0, votes=1,
                                distractors=1, checkpoint=checkpoint)
    assert len(records2) == 1 and verdicts2 == [True]
    assert second.calls == []
    assert len(checkpoint.read_text(encoding="utf-8").strip().splitlines()) == 1


def test_run_publie_la_reprise_et_le_nombre_de_paires_rejouees(tmp_path):
    """R3 (#17578) : une reprise n'est pas un run neuf.

    Le tirage des distracteurs consomme ``rng`` dans l'ordre des paires traitees ;
    une reprise repart d'un ``Random(seed)`` neuf et ne rejoue que les manquantes,
    donc les distracteurs different d'un run ininterrompu a ``seed`` egal. Le
    rapport doit le dire plutot que de laisser croire a un tirage unique.
    """
    texts = _texts()
    pairs = [_pair("fallacy", 1)]
    checkpoint = tmp_path / "val_fr.jsonl"

    fresh: dict = {}
    first = FakeTeacher([_reply("Un texte en deux phrases.", 60), _oracle("Sophisme A")])
    G.run(pairs, texts, first, lang="fr", seed=0, votes=1, distractors=1,
          checkpoint=checkpoint, stats=fresh)
    assert fresh == {"resumed": False, "n_resumed": 0, "n_todo": 1}

    resumed: dict = {}
    second = FakeTeacher([])
    G.run(pairs, texts, second, lang="fr", seed=0, votes=1, distractors=1,
          checkpoint=checkpoint, stats=resumed)
    assert resumed == {"resumed": True, "n_resumed": 1, "n_todo": 0}


# --------------------------------------------------------------------------
# Client HTTP : le dialecte thinking et l'hygiene des secrets
# --------------------------------------------------------------------------

def test_hub_teacher_refuse_un_repli_litteral_sans_cle(monkeypatch):
    monkeypatch.delenv(G.DEFAULT_API_KEY_ENV, raising=False)
    with pytest.raises(ValueError):
        G.HubTeacher()


def test_hub_teacher_porte_le_dialecte_vllm_et_le_retire_du_niveau_racine(monkeypatch):
    """Le piege mesure le 2026-10-09 : le thinking se coupe dans ``chat_template_kwargs``.

    Un ``enable_thinking`` au niveau racine est ignore par vLLM : le budget part
    en ``reasoning_tokens`` et le contenu revient vide a ``finish_reason: length``.
    """
    captured: dict = {}

    class FakeResponse:
        def __enter__(self):
            return self

        def __exit__(self, *exc):
            return False

        def read(self):
            return json.dumps({
                "model": "model-served",
                "choices": [{"message": {"content": "ok"}, "finish_reason": "stop"}],
                "usage": {"completion_tokens": 3, "prompt_tokens": 7},
            }).encode()

    def fake_urlopen(request, timeout=None):
        captured["body"] = json.loads(request.data.decode("utf-8"))
        return FakeResponse()

    monkeypatch.setattr(urllib.request, "urlopen", fake_urlopen)
    teacher = G.HubTeacher(api_key="cle-de-test")
    reply = teacher.complete("prompt")

    assert captured["body"]["chat_template_kwargs"] == {"enable_thinking": False}
    assert "enable_thinking" not in captured["body"]
    assert reply.text == "ok" and reply.completion_tokens == 3
    assert reply.finish_reason == "stop"
    assert reply.prompt_tokens == 7
    assert reply.response_model == "model-served"


# --------------------------------------------------------------------------
# Ancrage sur les vraies sources du depot
# --------------------------------------------------------------------------

def test_load_pairs_confronte_les_comptes_au_manifeste():
    """Les paires relues portent exactement les comptes declares par la tranche A."""
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    checked = 0
    for split in B.SPLITS:
        if not (PHASE2 / f"{split}.csv").exists():
            continue  # train.csv n'est pas suivi (volumineux)
        pairs = G.load_pairs(split)
        assert len(pairs) == manifest["counts"][split], split
        assert all(p.split == split for p in pairs)
        assert all(p.scenario_path and p.family for p in pairs)
        checked += 1
    assert checked >= 2, "aucun CSV de split relu : l'ancrage ne mesure rien"


def test_les_prompts_reels_ne_transmettent_aucun_exemple():
    """Anti-circularite cote PROMPT, mesuree sur les vraies donnees."""
    texts = B.load_texts()
    sample = G.stratified_sample(G.load_pairs("val"), 40, __import__("random").Random(0))
    for pair in sample:
        prompt = B.render_prompt(pair, texts, lang="fr")
        assert B.prompt_contains_example(pair, texts, "fr") is False
        key = G.node_key(pair)
        for example in texts["nodes"][key]["fr"][2]:
            if len(example) >= B.EXAMPLE_MIN_LEN:
                assert example not in prompt


def test_module_invocable_en_ligne_de_commande():
    """Le point d'entree CLI s'importe et repond : garde contre une erreur d'import."""
    result = subprocess.run(
        [sys.executable, "-m", "fallacy_detection.generate_teacher_corpus", "--help"],
        cwd=str(_SCRIPTS), capture_output=True, text=True,
        encoding="utf-8", errors="replace", timeout=120)
    assert result.returncode == 0, result.stderr
    assert "--distractors" in result.stdout


# --------------------------------------------------------------------------
# --report-only : le rapport se reconstruit depuis le checkpoint, sans maitre
# --------------------------------------------------------------------------

def _fake_run_dir(tmp_path, *, min_tokens: int = 25) -> Path:
    """Ecrit un checkpoint de deux paires et le rapport que l'ancien code rendait.

    Le second texte est **genere mais sous le plancher** : c'est le cas que
    l'ancien rapport ne pouvait pas montrer (``n_empty`` ne le voit pas).
    """
    from dataclasses import asdict
    records = [
        G.Record(pair_id="p1", split="val", polarity="fallacy", node_pk=1,
                 family="A", depth=1, is_leaf=True, scenario_path="s1",
                 lang="fr", node_key="F1",
                 text="Un texte assez long pour depasser le plancher de vingt-cinq.",
                 completion_tokens=60, finish_reason="stop", attempts=1),
        G.Record(pair_id="p2", split="val", polarity="fallacy", node_pk=2,
                 family="A", depth=1, is_leaf=True, scenario_path="s1",
                 lang="fr", node_key="F2",
                 text="Court.", completion_tokens=8, finish_reason="stop", attempts=2),
    ]
    verdicts = [True, False]
    lines = [json.dumps({**asdict(r), "roundtrip": v,
                         "example_overlap": r.example_overlap()}, ensure_ascii=False)
             for r, v in zip(records, verdicts)]
    (tmp_path / "val_fr.jsonl").write_text("\n".join(lines) + "\n", encoding="utf-8")
    # Rapport tel que l'ancien code le publiait : ni n_generated, ni
    # n_below_floor, ni provenance -- c'est l'ecart que #20137 a nomme.
    old = {
        "model": "m", "hub_url": "http://hub/v1/chat/completions", "split": "val",
        "lang": "fr", "seed": 0, "votes": 3, "distractors": 5,
        "max_tokens": 300, "min_tokens": min_tokens, "retries": 2,
        "checkpoint": "val_fr.jsonl", "seconds": 12.5,
        "n_pairs": 2, "n_empty": 0, "n_regenerated": 2,
        "mean_completion_tokens": 34.0, "example_overlap": 0,
        "roundtrip_measured": 2, "roundtrip_hits": 1, "roundtrip_rate": 0.5,
        "by_family": {"A": {"n": 2, "hit": 1, "measured": 2}},
    }
    (tmp_path / "report_val_fr.json").write_text(
        json.dumps(old, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return tmp_path


def test_rebuild_report_rejoue_summarise_sans_appeler_le_maitre(tmp_path, monkeypatch):
    """Le correctif #20137 se rejoue sur le checkpoint, sans modele ni reseau."""
    out = _fake_run_dir(tmp_path)

    def _interdit(*_args, **_kwargs):
        raise AssertionError("--report-only ne doit jamais construire de maitre")

    monkeypatch.setattr(G, "HubTeacher", _interdit)
    report, report_path, checkpoint = G.rebuild_report(
        out=out, split="val", lang="fr")

    # Ce que le correctif ajoute, et qui manquait au rapport d'origine.
    assert report["n_generated"] == 2
    assert report["n_below_floor"] == 1
    assert report["below_floor_pairs"] == ["p2"]
    # Ce qui etait deja juste est reproduit a l'identique.
    assert report["n_pairs"] == 2
    assert report["roundtrip_hits"] == 1
    assert report["roundtrip_rate"] == 0.5
    assert report["by_family"] == {"A": {"n": 2, "hit": 1, "measured": 2}}
    # Les parametres du run sont conserves tels quels, jamais re-inventes.
    assert report["min_tokens"] == 25
    assert report["seconds"] == 12.5
    assert report["model"] == "m"
    # L'historique de reprise n'est pas derivable : absence nommee, pas un zero.
    assert "resumed" not in report and "n_resumed" not in report
    prov = report["report_provenance"]
    assert prov["mode"] == "checkpoint-only"
    assert prov["source_checkpoint_rows"] == 2
    assert prov["absent_not_derivable"] == ["resumed", "n_resumed", "n_todo"]
    assert prov["source_checkpoint_sha256"] == __import__("hashlib").sha256(
        checkpoint.read_bytes()).hexdigest()
    assert report_path.name == "report_val_fr.json"


def test_report_only_ecrit_le_rapport_par_le_meme_chemin(tmp_path):
    """Le drapeau CLI ecrit le rapport reconstruit et rend 0."""
    out = _fake_run_dir(tmp_path)
    assert G.main(["--out", str(out), "--split", "val", "--lang", "fr",
                   "--report-only"]) == 0
    written = json.loads((out / "report_val_fr.json").read_text(encoding="utf-8"))
    assert written["n_below_floor"] == 1
    assert written["report_provenance"]["mode"] == "checkpoint-only"


def test_report_only_refuse_quand_le_checkpoint_manque(tmp_path):
    """Sans checkpoint il n'y a rien a rejouer : refus explicite, pas un rapport vide."""
    with pytest.raises(SystemExit) as exc:
        G.rebuild_report(out=tmp_path, split="val", lang="fr")
    assert "introuvable" in str(exc.value)


def test_le_rapport_committe_porte_les_cles_de_fidelite():
    """Le rapport committe est en accord avec son checkpoint (garde d'artefact).

    Un run neuf reecrit les deux fichiers ensemble ; une retouche du code sans
    regeneration du rapport -- l'ecart que #20137 a laisse -- echoue ici.
    """
    data = REPO / "MyIA.AI.Notebooks/GenAI/FallacyDetection/data/teacher"
    report = json.loads((data / "report_val_fr.json").read_text(encoding="utf-8"))
    rows = [ln for ln in (data / "val_fr.jsonl").read_text(encoding="utf-8")
            .splitlines() if ln.strip()]
    for key in ("n_generated", "n_below_floor", "below_floor_pairs"):
        assert key in report, f"{key} absent : le rapport precede le correctif #20137"
    assert report["n_pairs"] == len(rows)
    assert report["report_provenance"]["source_checkpoint_rows"] == len(rows)
