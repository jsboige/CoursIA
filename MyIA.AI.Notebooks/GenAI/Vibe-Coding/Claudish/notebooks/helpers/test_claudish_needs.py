"""Témoin du portage côté agent du canal `claudish-needs` (#11556).

Chaque test de ce fichier **rejoue un vecteur du fork**
(`jsboige/claudish` @ `49423dda5`,
`packages/cli/src/fork/capability-vocabulary.test.ts`) : le port Python et
l'implémentation TypeScript du proxy doivent rendre **le même verdict** sur
la même entrée. C'est le témoin croisé : il échoue si l'un des deux dévie.

Le port seul ne prouverait rien (un port peut diverger en silence) ; le
témoin seul ne prouverait rien non plus (un test qui rejoue des vecteurs
reformules ne prouve pas la portee). Les deux ensemble disent : *le contrat
que l'agent ecrit est le contrat que le proxy lit*.

Stdlib + pytest uniquement : aucun reseau, aucun appel au proxy.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from claudish_needs import (  # noqa: E402  (chemin pose avant l'import)
    COST_CLASSES,
    DEPTHS,
    FIELDS,
    FENCE,
    build_declaration,
    channel_contract,
    is_vocab_enabled,
    parse_declaration,
)


def fence(payload: str) -> str:
    """Meme gabarit que la fonction `fence` du test du fork."""
    return "```" + FENCE + "\n" + payload + "\n```"


# --------------------------------------------------------------------------
# parseCapabilityDeclaration — vecteurs du fork, un par un
# --------------------------------------------------------------------------


def test_sans_balise_le_texte_ne_declaire_pas():
    """Vecteur fork « no marker in text → null »."""
    assert parse_declaration("prose d'assistant, aucune fence") is None
    assert parse_declaration('```json\n{"v":1,"vision":true}\n```') is None


def test_declaration_complete_leve_tous_les_champs():
    """Vecteur fork « full valid declaration parses with every field »."""
    decl = parse_declaration(
        "Working on it.\n"
        + fence(
            '{"v":1,"vision":true,"context_tokens_min":200000,'
            '"reasoning_depth":"high","tool_call_density":"low",'
            '"cost_class":"budget"}'
        )
    )
    assert decl == {
        "v": 1,
        "vision": True,
        "context_tokens_min": 200000,
        "reasoning_depth": "high",
        "tool_call_density": "low",
        "cost_class": "budget",
    }


def test_version_presente_but_vide_rejette_le_bloc():
    """Vecteur differential : `v` present et non nul doit valoir 1.

    Le differentiel (port Python contre implementation TypeScript du fork)
    a trouve cet ecart : un `v` a `null` est **present** cote fork, donc
    `null !== undefined` et le bloc entier est rejete. Un port qui lit
    « absent » et « null » comme la meme chose accepte le bloc — et
    diverge en silence. Le port distingue donc les deux.
    """
    assert parse_declaration(fence('{"v":null,"vision":true}')) is None
    assert parse_declaration(fence('{"v":true,"vision":true}')) is None
    assert parse_declaration(fence('{"v":"1","vision":true}')) is None
    # Un `v` numerique qui vaut 1 reste accepte (JSON `1.0` est le nombre 1).
    assert parse_declaration(fence('{"v":1.0,"vision":true}')) == {"v": 1, "vision": True}


def test_sous_ensemble_et_champs_inconnus_jetes():
    """Vecteur fork « subset declaration parses; unknown fields are dropped »."""
    decl = parse_declaration(
        fence('{"v":1,"vision":false,"jailbreak":"please","extra":{"nested":1}}')
    )
    assert decl == {"v": 1, "vision": False}


def test_version_absente_accepted_version_fausse_rejete():
    """Vecteur fork « v may be omitted; wrong v is rejected outright »."""
    assert parse_declaration(fence('{"vision":true}')) == {"v": 1, "vision": True}
    assert parse_declaration(fence('{"v":2,"vision":true}')) is None


def test_champs_mal_types_ou_hors_enumeres_jetes_sans_echec():
    """Vecteur fork « mistyped and out-of-enum fields are dropped, not fatal »."""
    decl = parse_declaration(
        fence(
            '{"vision":"true","context_tokens_min":-5,'
            '"reasoning_depth":"extreme","cost_class":"free",'
            '"tool_call_density":"high"}'
        )
    )
    assert decl == {"v": 1, "tool_call_density": "high"}


def test_plancher_contextuel_arrete_les_non_finis():
    """Vecteur fork « float context floor is floored; non-finite rejected »."""
    assert parse_declaration(fence('{"context_tokens_min":123.9}')) == {
        "v": 1,
        "context_tokens_min": 123,
    }
    assert parse_declaration(fence('{"context_tokens_min":Infinity}')) is None


def test_le_dernier_bloc_complet_gagne():
    """Vecteur fork « last complete block wins »."""
    texte = (
        fence('{"vision":true}')
        + "\ntexte de resume\n"
        + fence('{"vision":false,"cost_class":"any"}')
    )
    assert parse_declaration(texte) == {"v": 1, "vision": False, "cost_class": "any"}


def test_fence_non_ferme_ne_declaire_pas():
    """Vecteur fork « unclosed fence does not parse »."""
    assert parse_declaration("```" + FENCE + '\n{"vision":true}') is None


def test_json_malforme_ne_declaire_pas():
    """Vecteur fork « malformed JSON → null »."""
    assert parse_declaration(fence('{"vision":')) is None
    assert parse_declaration(fence("not json at all")) is None


def test_bloc_sans_champ_reconnu_est_du_bruit():
    """Vecteur fork « block holding only unrecognized fields → null »."""
    assert parse_declaration(fence('{"v":1,"mood":"optimistic"}')) is None


def test_charge_non_objet_ne_declare_pas():
    """Vecteur fork « non-object payloads → null »."""
    assert parse_declaration(fence("[1,2,3]")) is None
    assert parse_declaration(fence('"a string"')) is None
    assert parse_declaration(fence("null")) is None


def test_entree_non_chaine_ne_declare_pas_sans_echouer():
    """Vecteur fork « non-string input → null, never throws »."""
    assert parse_declaration(None) is None
    assert parse_declaration(123) is None
    assert parse_declaration({"v": 1}) is None


# --------------------------------------------------------------------------
# isCapabilityVocabEnabled — vecteurs du fork
# --------------------------------------------------------------------------


def test_porte_fermee_par_defaut():
    """Vecteur fork « default off — unset or empty is inert »."""
    assert is_vocab_enabled({}) is False
    assert is_vocab_enabled({"CLAUDISH_CAPABILITY_VOCAB": ""}) is False
    assert is_vocab_enabled({"CLAUDISH_CAPABILITY_VOCAB": "0"}) is False
    assert is_vocab_enabled({"CLAUDISH_CAPABILITY_VOCAB": "off"}) is False


def test_porte_ouverte_explicitement():
    """Vecteur fork « explicit opt-in, case-insensitive, whitespace-tolerant »."""
    assert is_vocab_enabled({"CLAUDISH_CAPABILITY_VOCAB": "1"}) is True
    assert is_vocab_enabled({"CLAUDISH_CAPABILITY_VOCAB": "true"}) is True
    assert is_vocab_enabled({"CLAUDISH_CAPABILITY_VOCAB": "YES"}) is True
    assert is_vocab_enabled({"CLAUDISH_CAPABILITY_VOCAB": " on "}) is True


# --------------------------------------------------------------------------
# Le canal vu du côté agent : emission, aller-retour, refus d'emission
# --------------------------------------------------------------------------


def test_allers_retour_le_bloc_ecrit_est_relu_a_l_identique():
    """Ce que l'agent ecrit est ce que le proxy lira (aller-retour)."""
    bloc = build_declaration(
        vision=True,
        context_tokens_min=200000,
        reasoning_depth="high",
        tool_call_density="low",
        cost_class="budget",
    )
    assert parse_declaration(bloc) == {
        "v": 1,
        "vision": True,
        "context_tokens_min": 200000,
        "reasoning_depth": "high",
        "tool_call_density": "low",
        "cost_class": "budget",
    }


def test_le_bloc_emis_est_bien_un_bloc_claudish_needs():
    """La balise est la cle du canal : une autre balise ne sera pas levee."""
    bloc = build_declaration(vision=True)
    assert bloc.startswith("```" + FENCE + "\n")
    assert bloc.endswith("\n```")
    corps = bloc[len(FENCE) + 3 : -3]
    assert json.loads(corps) == {"v": 1, "vision": True}


def test_emission_invalide_refusee_par_l_agent():
    """Le proxy jette un champ mal type en silence ; l'agent, lui, refuse.

    Ecrire un bloc invalide ferait croire a l'agent qu'il a declare ; mieux
    vaut une exception qu'une declaration fantome.
    """
    with pytest.raises(ValueError):
        build_declaration(reasoning_depth="extreme")
    with pytest.raises(ValueError):
        build_declaration(cost_class="free")
    with pytest.raises(ValueError):
        build_declaration(context_tokens_min=-1)
    with pytest.raises(ValueError):
        build_declaration(vision="true")
    with pytest.raises(ValueError):
        build_declaration()


def test_le_vocabulaire_public_est_celui_du_fork():
    """Les champs annonces sont ceux que le proxy reconnait."""
    assert FIELDS == (
        "vision",
        "context_tokens_min",
        "reasoning_depth",
        "tool_call_density",
        "cost_class",
    )
    assert DEPTHS == ("low", "medium", "high")
    assert COST_CLASSES == ("budget", "any")


def test_le_descripteur_du_canal_nomme_les_champs_et_la_porte():
    """Le descripteur sert aux carnets : il doit nommer chaque champ."""
    descripteur = channel_contract()
    for champ in FIELDS:
        assert champ in descripteur
    assert "CLAUDISH_CAPABILITY_VOCAB" in descripteur
    # Le contrat reste consultatif : aucune consigne de risque, de reprise.
    assert "avis" in descripteur
