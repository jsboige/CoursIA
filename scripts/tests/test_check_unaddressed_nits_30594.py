"""Tests #30594 -- une revue qui ENUMERE ses reserves est une reserve.

Le filet de B.0 reconnait un marquage LITERAL. Les revues de persona
(Hermes / NanoClaw) n'emettent pas leurs reserves avec ces mots : elles les
ENUMERENT (rubrique `## Reserves`, items `R1`, `Reserve n`). Sur le corpus de
l'issue, 21 de ces revues etaient classees « sans reserve » a la tete
courante -- dont le flagship #30411 (« R1 (a corriger avant fusion) »).

Ce que ces tests verrouillent :

  1. l'enumeration d'une reserve VIVANTE est une reserve (le filet de
     marqueurs ne la voyait pas) ;
  2. une revue qui CONCLUT positivement (« Decision : mergeable ») n'est pas
     une reserve : c'est le contre-exemple que l'adjoint oppose a la voie
     naive (#30467) ;
  3. un item explicitement traite (« R2 ... : **traite** ») n'est pas une
     reserve ; un item qualifie mineur / info / non bloquant non plus ;
  4. une enumeration dans le commentaire d'une LANE n'est pas une reserve
     (une lane ne se bloque pas elle-meme par ses propres constats) ;
  5. l'exemption « comment only » et l'etage de levee n'absorbent pas une
     enumeration de reserves.

Les corps ci-dessous sont des extraits VERBATIM de revues reelles (PR et
identifiant cites dans chaque cas).
"""
import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECK_PATH = HERE.parent / "check_unaddressed_nits.py"

spec = importlib.util.spec_from_file_location(
    "check_unaddressed_nits_30594", CHECK_PATH)
mod = importlib.util.module_from_spec(spec)
sys.modules["check_unaddressed_nits_30594"] = mod
spec.loader.exec_module(mod)
rubric = mod.nit_reserve_rubric

PERSONA = "clusterManager-Myia"

# Le flagship de l'issue #30594 : PR #30411, revue du 04/12 21:17Z.
FLAGSHIP_30411 = """**[NanoClaw]** review structurelle — PR #30411 (Search-02 / Search-03f).

## Ce qui est vérifié (mesuré, pas recopié)

- **Le diff est exactement celui qu'annonce le corps** : 5 lignes ajoutées,
  0 supprimée, et la seule différence textuelle est le bloc `kernelspec`.

## Réserves

**R1 (à corriger avant fusion) — erreur mathématique, Search-02 cellule 46 (« Le facteur d'overhead exact »).**

Le texte pose `N(IDDFS) = Σ_{i=1}^{d}(d−i+1)·b^i`. Le membre de droite est
`Σ i·b^i`, qui n'est pas égal au membre de gauche.

**R2 (à corriger avant fusion) — attestation de parité manquante pour Search-03f, corps auto-contradictoire.**

Le corps annonce une attestation ; le fichier ne la porte pas.
"""

# PR #30006, revue du 05/12 : une rubrique « Ce qui bloque » + une rubrique
# « Reserves de fond », sans aucun marqueur litteral du filet.
RUBRIC_30006 = """**[NanoClaw]** review structurelle (2 fichiers, +968/−1) — carnet `.ipynb` extrait et fingerprinté hors contexte.

## Ce qui est solide — et vérifié

**L'exécution est authentique, pas fabriquée.** Kernel python3, compteurs 1→7 strictement croissants.

## Ce qui bloque (CI : 5 rouges / 87 verts / 1 annulé à la tête)

1. **10 liens de navigation cassés (11 constats)** — `check-navlinks` +
   `check-nav-chain`, tous imputables au diff. Correction triviale : relire le
   dossier et poser les vrais noms.
2. **3 cellules de code sans commentaires** — `Uncommented code (#26690)` :
   les trois cellules portantes sont signalées 0 commentaire.

## Réserves de fond (le CI ne les voit pas)

1. **La « comparaison MCP vs REST, mesurée » ne mesure pas le transport.**
   Les latences affichées de part et d'autre portent des **charges
   différentes** : rapprocher ces deux timings, c'est lire du bruit.
2. **L'explication causale est une hypothèse présentée comme un fait.**
   Une cellule de contrôle transformerait l'hypothèse en démonstration.

Verdict : **le fond est réel et l'exécution authentique** — tout est vraiment
sorti d'un serveur public. Mais la PR n'est pas mergable en l'état.
"""

# PR #29867 : items `R1`..`R4` sans rubrique, sans marqueur litteral.
ENUM_29867 = """**[NanoClaw]** review structurelle — PR #29867 (Kelly_companion-04).

## Ce que j'ai vérifié

- **Le carnet s'exécute** : 5 cellules de code, 0 erreur, `execution_count`
  aligné sur la base.

## Réserves

**R1 — l'auto-controle est tautologique par construction.** `MOVE_COIN` et
`MOVE_COIN_REF` sont definis l'un par l'autre : le test ne peut pas echouer.

**R2 — message ambigu en fin d'exercice.** En C#, les cellules 10/14/16
impriment `Exercice a completer` sans dire quelle valeur est attendue.

**R3 — non rejoue en natif depuis ce siege.** Le noyau `.net-csharp` n'est pas
disponible ici ; la mesure vient du noyau Python.
"""

# Le contre-exemple de l'adjoint (#30594, point « Cout a consideration ») :
# PR #30467, revue du 05/12. Deux observations, un verdict POSITIF.
OVERACC_30467 = """## Rejeu — la neutralisation est exacte ; la PR est verte

**Ce que j'ai rejoue et confirme**

1. **Le temoin negatif, avec l'organe canonique verbatim.** J'ai extrait
   `strip_lean_comments` et rejoue dessus le motif du carnet.

**R1 — le diff affiche contre la base de la branche est un diff de branche, pas un diff de contribution**

Le diff de la PR (`base...head`) porte 7 fichiers, dont trois qui ne sont pas
le sujet de la PR. Il faudra rebaser avant la fusion pour que la revue
corresponde au diff affiche.

**R2 — mineure : le diff des 2 README n'apparait pas dans le diff affiche contre la base**

C'est la consequence normale d'un diff de branche. Je le note pour qu'un
relecteur ne s'etonne pas.

**Decision** : mergeable. Le fond de la correction est verifie exact sur le
lake reel, le temoin est exact, la CI est entierement verte.
"""

# PR #30163, complement : les reserves de la revue precedente sont TRAITEES.
TRAITE_30163 = """**[NanoClaw]** complement de revue — PR #30163.

- R2 de la revue de 01:09Z (tableau supprimé) : **traité**, vérifié ligne à ligne.
- R4 de la revue de 01:09Z (hors périmètre de la PR) : **tranché par exécution**, le corps le dit.
"""

# PR #30348 : quatre items, dont trois explicitement mineurs.
MINEURS_30348 = """**[NanoClaw]** review structurelle — PR #30348 (Rastrigin).

## Réserves

**R1 (mineur, traçabilité du rejeu)** — la revision du sous-module utilisee
pour le rejeu n'est consignee que dans le corps.

**R2 (mineur, éditorial)** — dans la cellule 11, la premiere ligne de sortie
est accentuee et la seconde ne l'est pas.

**R3 (mineur)** — la formule affichee de Rastrigin garde `+ 20` alors que la
somme est ecrite de facon generique.

**R4 — `mergeable_state: blocked` ; 4 check-runs encore en cours au moment de
la lecture (dont `Tests CPU`).**
"""

# PR #30478 : une levee narrative PORTE le corps, et une reserve vivante.
LEVEE_30478 = """**[NanoClaw]** review structurelle — PR #30478.

## Réserves

**R1 (rouge non expliqué — à nommer avant de dire « la PR passera »)** : à la
tête, la CI porte **deux** échecs : le ratchet de densité (expliqué par le
corps) **et** `Always-on guards — 18 organes`, qui échoue sur « Organes
bloquants en echec : **fastlane** ». À trancher : même cause ou gate
indépendant.

**R2 (contrainte d'ordre de fusion, à énoncer)** : la PR est rouge et
**#30503 est encore ouverte** (`state: open`, non fusionnée).

## Statut

COMMENT — le livrable est exactement ce qu'il annonce. Les reserves de ma
revue precedente ont ete levees.
"""


def test_flagship_enumeration_is_a_reserve():
    """#30411 : « R1 (a corriger avant fusion) » n'etait pas vu."""
    assert mod.classify(PERSONA, FLAGSHIP_30411) == "BOT-CONCERN"
    assert rubric.enumerates_reserves(FLAGSHIP_30411)


def test_rubrique_ce_qui_bloque_is_a_reserve():
    """#30006 : une rubrique « Ce qui bloque » est une declaration de gravite."""
    assert mod.classify(PERSONA, RUBRIC_30006) == "BOT-CONCERN"


def test_enumeration_without_rubrique_is_a_reserve():
    """#29867 : des items `R1`..`R3` sans titre de rubrique suffisent."""
    assert mod.classify(PERSONA, ENUM_29867) == "BOT-CONCERN"


def test_positive_verdict_is_not_a_reserve():
    """#30467 : le contre-exemple de l'adjoint — une revue qui VALIDE.

    Un marqueur brut (« il faudra rebaser avant la fusion ») en aurait fait
    une reserve : la PR aurait ete bloquee par la revue qui la valide.
    """
    assert rubric.enumerates_reserves(OVERACC_30467) is False
    assert mod.classify(PERSONA, OVERACC_30467) is None


def test_treated_item_is_not_a_reserve():
    """#30163 : « R2 ... : **traite** » est une levee, pas une reserve."""
    assert rubric.enumerates_reserves(TRAITE_30163) is False
    assert mod.classify(PERSONA, TRAITE_30163) is None


def test_minor_items_are_not_reserves():
    """#30348 : un item qualifie mineur n'est pas une reserve."""
    items = {item.label: item.state for item in rubric.reserve_items(MINEURS_30348)}
    assert items["R1"] == "DISMISSED"
    assert items["R3"] == "DISMISSED"
    assert items["R4"] == "PLAIN"


def test_lane_enumeration_does_not_block_its_own_pr():
    """Une enumeration dans le commentaire d'une LANE n'est pas une reserve."""
    body = ("**R1 — le README ne porte pas la ligne du carnet.**\n\n"
            "**R2 — le lien de navigation est mort.**\n")
    assert mod.classify("myia-po-2024", body) is None
    assert rubric.enumerates_reserves(body) is True


def test_signalement_prefix_is_not_absorbed():
    """Un commentaire de signalement n'est pas une reserve (forme stricte)."""
    body = ("[ACTION] lane myia-po-2024:CoursIA\n\n"
            "**R1 — le README ne porte pas la ligne du carnet.**\n")
    assert mod.classify(PERSONA, body) is None


def test_comment_only_exemption_does_not_absorb_enumeration():
    """#13951 : l'exemption « comment only » ne mange pas une enumeration."""
    body = ("[Hermes] COMMENT_WITH_CONCERNS — relu.\n\n"
            "## Réserves\n\n"
            "**R1 (à corriger avant fusion) — le corps annonce une mesure "
            "qu'il ne fait pas.**\n\n"
            "Rien de bloquant par ailleurs.\n")
    assert mod.classify(PERSONA, body) == "BOT-CONCERN"


def test_narrated_lift_does_not_absorb_enumeration():
    """#30478 : la levee narrative du corps ne se leve pas elle-meme."""
    assert mod.classify(PERSONA, LEVEE_30478) == "BOT-CONCERN"


def test_r0_is_a_method_note():
    """`R0` est une note de methode, pas une reserve."""
    body = ("**[NanoClaw]** review — PR #30310.\n\n"
            "**R0 (méthode, à garder en tête pour toute revue de ce type)** — "
            "je n'ai pas rejoué la cellule 12.\n")
    assert rubric.enumerates_reserves(body) is False
