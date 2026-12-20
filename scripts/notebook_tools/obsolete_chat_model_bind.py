#!/usr/bin/env python3
"""La COUCHE DE RÉSOLUTION des modèles de chat (#26364, tranche T7).

`scripts/notebook_tools/check_obsolete_chat_model.py` (l'organe) MESURE et
signale : il marche dans les cellules d'un carnet, retient les affectations,
puis accusé les appels de chat dont le modèle RÉSOLU est obsolète. Toute la
décision de résolution -- ce qu'un nom vaut, où une valeur liée doit être
écrite, comment une expression de modèle se résout -- sort ici, dans un
module PUR.

Ce module ne parle à PERSONNE : ni réseau, ni disque, ni horloge, ni journal.
Il ne rend aucun code de sortie, ne lit aucun fichier, n'en écrit aucun. Il
reçoit des structures DÉJÀ LUES (des nœuds de l'arbre syntaxique, des tables
de liaison) et rend des structures (des décisions, des liaisons). C'est ce
qui le rend testable hors ligne, sur des fragments d'AST écrits à la main.

La seule importation de la bibliothèque standard est `urllib.parse` : c'est
un analyseur de CHAÎNE (aucune socket, aucune ouverture d'URL), utilisé pour
lire le chemin d'une URL. `ast` sert à regarder les nœuds reçus, jamais à
aller les chercher sur le disque.

Ce qui se DÉCIDE ici
--------------------
* la CLASSE d'un appel (`classify_chat_call`) : est-ce un site de chat, et
  le modèle y est-il positionnel ?
* la VALEUR d'une expression (`bind_value`) : littéral, défaut
  d'environnement, alias, paramètre, ou non résolu ;
* la DESTINATION d'une liaison (`plan_bind_target`) : quel conteneur reçoit
  la valeur, et quels conteneurs sont purgés ;
* la STRATÉGIE de résolution d'une expression de modèle
  (`plan_resolve_model_expr`) : évaluer, résoudre un nom, différer un
  `self.X`, ou signaler une non-résolution.

Ce qui reste dans l'organe
--------------------------
* la MESURE : la marche dans les cellules, les lectures de carnet, les
  écritures de rapport, les codes de sortie ;
* l'APPLICATION des décisions : écrire la liaison dans la table, évaluer le
  modèle, consigner le finding ou la non-résolution.

Le vocabulaire -- `Binding`, `Ctx`, les tables de liaison -- est POSSÉDÉ par
ce module : l'organe l'IMPORTE (une seule définition, deux consommateurs),
jamais recopié. Les quatre noms historiques restent accessibles depuis
l'organe : ce sont des ALIAS vers ce module, pas une décision de l'organe.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass, field
from urllib.parse import urlsplit

__all__ = [
    "Binding",
    "Ctx",
    "Resolution",
    "SlotWrite",
    "UNRESOLVED",
    "attr_chain",
    "bind_value",
    "class_attr_bindings",
    "classify_chat_call",
    "indexed_tables",
    "multi_tables",
    "plan_bind_target",
    "plan_resolve_model_expr",
    "reorigin",
    "targets_chat_completions",
]


# ---------------------------------------------------------------------------
# Structures
# ---------------------------------------------------------------------------

@dataclass
class Binding:
    """Valeur statique liée à un nom (littéral, défaut d'env, ou inconnue)."""
    value: str | None
    kind: str            # "literal" | "env_default" | "unresolved"
    origin: str          # chaîne humaine citée dans le finding
    node_id: int | None = None  # id() du nœud Constant d'origine


UNRESOLVED = Binding(None, "unresolved", "non resolu")


@dataclass
class Ctx:
    """Contexte lexical pendant la marche."""
    cell_index: int
    func_name: str | None = None
    func_params: dict | None = None   # nom -> Binding | None (sans défaut)
    class_name: str | None = None
    locals: dict = field(default_factory=dict)       # nom -> Binding
    local_dicts: dict = field(default_factory=dict)  # nom -> {clé: Binding}
    multi_dicts: dict = field(default_factory=dict)  # nom -> [{clé: Binding}, ...]
    local_dict_model: dict = field(default_factory=dict)  # nom -> node "model"
    #: nom -> nœud du DICT LITERAL lui-même (entier pour les paramètres
    #: de la requête : `temperature`, `max_tokens`).
    local_dict_body: dict = field(default_factory=dict)
    #: (#28517) nom -> nœud `Request(...)` lié à ce nom, pour les appels
    #: `urlopen(<nom>)` -- la forme dominante du dépôt (URL et `data=`
    #: s'en lisent ensuite à l'appel).
    local_requests: dict = field(default_factory=dict)
    #: (#28955) nom -> LISTE des nœuds de valeur affectés à ce nom, une
    #: par branche : une URL écrite dans un `if/else` à DEUX valeurs
    #: candidates, et le site existe dès que l'une cible la route chat.
    local_url_nodes: dict = field(default_factory=dict)
    #: (#32364) nom -> nom de CLASSE : l'instance est TYPÉE par une
    #: instanciation visible (`bot = Bot()`), donc ses attributs de
    #: classe sont lisibles. Aucune instance non typée n'est devinée.
    local_instances: dict = field(default_factory=dict)


# ---------------------------------------------------------------------------
# Aides AST
# ---------------------------------------------------------------------------

def attr_chain(node: ast.AST) -> list[str]:
    """Chaîne d'attributs d'une expression (`client.chat...create` ->
    ["client", "chat", "completions", "create"]). Vide si la base n'est pas
    un simple Name."""
    parts: list[str] = []
    while isinstance(node, ast.Attribute):
        parts.append(node.attr)
        node = node.value
    if isinstance(node, ast.Name):
        parts.append(node.id)
    parts.reverse()
    return parts


def targets_chat_completions(node: ast.AST | None) -> bool:
    """Retourne vrai si l'URL contient explicitement la route chat.

    Pour les f-strings, seule la partie littérale est examinée :
    `f"{base}/chat/completions"` est reconnu, alors qu'un endpoint
    dynamique sans cette route reste hors périmètre.
    """
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        template = node.value
    elif isinstance(node, ast.JoinedStr):
        # Garder les séparateurs query/fragment entre segments littéraux,
        # même si une interpolation les sépare du texte qui suit.
        template = "".join(value.value if isinstance(value, ast.Constant)
                           and isinstance(value.value, str) else "{variable}"
                           for value in node.values)
    else:
        return False
    try:
        path = urlsplit(template).path
    except ValueError:
        return False
    return path.rstrip("/").endswith("/chat/completions")


# ---------------------------------------------------------------------------
# Classe d'un appel
# ---------------------------------------------------------------------------

def classify_chat_call(call: ast.Call, dspy_imported: bool,
                       request_urls_for=None) -> tuple[str, bool] | None:
    """Classe un Call en site chat -> (libellé, model_positionnel_bool).

    `model_positionnel_bool` dit si le premier argument positionnel est le
    modèle (vrai pour l'API OpenAI chat et les constructeurs, faux sinon).

    `request_urls_for` résout un NOM d'URL en CANDIDATS (#28955) : une URL
    affectée en plusieurs branches (if/else) est un site chat dès que l'une
    des branches cible la route -- la route retenue à l'exécution ne se
    laisse pas deviner, mais le site, lui, existe.
    """
    parts = attr_chain(call.func)
    if not parts:
        return None
    if len(parts) >= 3 and tuple(parts[-3:]) == ("chat", "completions", "create"):
        return "chat.completions.create", True
    if len(parts) >= 3 and tuple(parts[-3:]) == ("chat", "completions", "parse"):
        return "chat.completions.parse", True
    if len(parts) >= 2 and tuple(parts[-2:]) == ("responses", "create"):
        return "responses.create", True
    if len(parts) >= 2 and tuple(parts[-2:]) == ("ChatCompletion", "create"):
        return "ChatCompletion.create", True
    if parts and parts[-1] == "ChatOpenAI":
        return "ChatOpenAI", True
    # Connecteur semantic_kernel (#28955) : OpenAIChatCompletion(...) est la
    # CONSTRUCTION d'un service de chat, pas un appel -- la requête est
    # émise par le noyau, plus tard. La forme est reconnue (le modèle
    # configuré est lu et RAPPORTÉ) mais le site n'est pas une exécution :
    # voir CONSTRUCTOR_LABELS.
    if parts and parts[-1] == "OpenAIChatCompletion":
        return "sk.OpenAIChatCompletion", True
    if len(parts) == 2 and parts == ["dspy", "LM"]:
        return "dspy.LM", True
    if len(parts) == 1 and parts == ["LM"] and dspy_imported:
        return "dspy.LM", True
    # HTTP brut (forme non-SDK, #25072) : requests.post / httpx.post /
    # urllib.request.urlopen dont l'URL cible */chat/completions. Le model
    # n'est PAS l'argument positionnel (c'est l'URL) : positional=False,
    # extraction du "model" dans le corps (json=/data=) via _http_model_node.
    if (tuple(parts[-2:]) in (("requests", "post"), ("httpx", "post"))
            or tuple(parts[-3:]) == ("urllib", "request", "urlopen")):
        url = call.args[0] if call.args else next(
            (kw.value for kw in call.keywords if kw.arg == "url"), None)
        if (tuple(parts[-3:]) == ("urllib", "request", "urlopen")
                and isinstance(url, ast.Call)
                and attr_chain(url.func)[-1:] == ["Request"]):
            url = url.args[0] if url.args else next(
                (kw.value for kw in url.keywords if kw.arg == "url"), None)
        # (#28517) : un Request CONSTRUIT A PART, passe à urlopen par son
        # NOM -- le résolveur remonte l'URL du Request lié à ce nom.
        # (#28955) : cette URL peut elle-même être un NOM affecté en
        # plusieurs branches -- TOUS les candidats sont testés.
        candidates = [url]
        if (tuple(parts[-3:]) == ("urllib", "request", "urlopen")
                and isinstance(url, ast.Name)
                and request_urls_for is not None):
            candidates = request_urls_for(url.id)
        if any(targets_chat_completions(candidate) for candidate in candidates):
            return "http.chat.completions", False
    return None


# ---------------------------------------------------------------------------
# Valeur d'une expression
# ---------------------------------------------------------------------------

def bind_value(node: ast.AST | None, ctx: Ctx,
               module_values: dict[str, Binding]) -> Binding:
    """La VALEUR d'une expression affectée (pur).

    Un littéral est sa propre valeur ; un défaut d'environnement est la
    valeur déclarée dans la source (seul chemin statiquement visible) ; un
    alias est la valeur de la cible ; tout le reste est `UNRESOLVED`.

    `module_values` est la table des liaisons de scope MODULE, reçue en
    paramètre : ce module ne tient aucun état.
    """
    if node is None:
        return UNRESOLVED
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return Binding(node.value, "literal",
                       f"litteral (cell {ctx.cell_index})", id(node))
    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.Or):
        # `variable or os.environ.get("M", "<modèle>")` : les opérandes
        # s'évaluent de gauche à droite et le premier littéral VRAI
        # court-circuite, donc le premier littéral déclaré est la valeur
        # statiquement visible -- et c'est le repli par défaut de la
        # chaîne. Sans ce cas, la chaîne n'était ni trouvée ni même
        # `unresolved` proprement : le littéral restait une mention doc
        # et le site chat tombait en `unresolved` (faux négatif mesuré
        # sur `scripts/slides/livecoding_video_pipeline.py`, repli
        # `gpt-4o-mini`).
        for operand in node.values:
            candidate = bind_value(operand, ctx, module_values)
            if candidate.value is not None:
                return Binding(candidate.value, candidate.kind,
                               f"repli 'or' -> {candidate.origin}",
                               candidate.node_id)
        return Binding(None, "unresolved", "chaine 'or' sans litteral")
    if isinstance(node, ast.Call):
        parts = attr_chain(node.func)
        if parts and (tuple(parts[-1:]) == ("getenv",)
                      or tuple(parts[-2:]) == ("environ", "get")):
            if (len(node.args) >= 2
                    and isinstance(node.args[1], ast.Constant)
                    and isinstance(node.args[1].value, str)):
                var = (node.args[0].value
                       if isinstance(node.args[0], ast.Constant)
                       and isinstance(node.args[0].value, str) else "?")
                return Binding(node.args[1].value, "env_default",
                               f'defaut de os.getenv("{var}", ...) '
                               f'(cell {ctx.cell_index})',
                               id(node.args[1]))
            return Binding(None, "unresolved",
                           "os.getenv sans defaut litteral")
    if isinstance(node, ast.Name):
        if node.id in ctx.locals:
            local = ctx.locals[node.id]
            return Binding(local.value, local.kind,
                           f'"{node.id}" (local) <- {local.origin}',
                           local.node_id)
        if ctx.func_params is not None and node.id in ctx.func_params:
            param = ctx.func_params[node.id]
            return param if param is not None else UNRESOLVED
        if node.id in module_values:
            binding = module_values[node.id]
            return Binding(binding.value, binding.kind,
                           f'"{node.id}" <- {binding.origin}',
                           binding.node_id)
    return UNRESOLVED


# ---------------------------------------------------------------------------
# Destination d'une liaison
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SlotWrite:
    """Une ÉCRITURE unitaire décidée ici, appliquée par l'organe.

    `container` nomme la table de destination ; `mode` dit ce qu'on y fait :
    `"set"` (remplace la valeur), `"remove"` (purge la clé) ou `"append"`
    (empile, pour les attributs d'instance).
    """
    container: str
    name: str
    value: object = None
    mode: str = "set"
    class_name: str = ""
    attr: str = ""


def reorigin(binding: Binding, ctx: Ctx) -> Binding:
    """L'ORIGINE d'une valeur liée à un attribut d'instance (pur)."""
    return Binding(binding.value, binding.kind,
                   f"{binding.origin} (self.{ctx.class_name}, cell {ctx.cell_index})",
                   binding.node_id)


def plan_bind_target(target: ast.AST, binding: Binding,
                     dict_binding: dict | None, ctx: Ctx,
                     list_binding: list | None = None
                     ) -> tuple[SlotWrite, ...]:
    """OÙ une valeur liée doit être écrite (pur : aucun effet).

    Le plan dit TOUT ce que l'organe doit écrire, et dans quel ordre : les
    tables visées, les clés purgées, la valeur à empiler. L'organe n'a plus
    qu'à l'appliquer -- il ne décide plus rien.

    La doctrine de scope est celle de l'organe : dans un corps de fonction
    ou de classe, la locale ne sort JAMAIS du scope ; au niveau module,
    une liaison scalaire remplace la table du dictionnaire et la table de la
    batterie.
    """
    local_scope = ctx.func_name is not None or ctx.class_name is not None
    if isinstance(target, ast.Name):
        name = target.id
        if local_scope:
            if list_binding is not None:
                return (SlotWrite("multi_dicts", name, list_binding),
                        SlotWrite("locals", name, mode="remove"),
                        SlotWrite("local_dicts", name, mode="remove"))
            if dict_binding is not None:
                return (SlotWrite("local_dicts", name, dict_binding),
                        SlotWrite("multi_dicts", name, mode="remove"))
            return (SlotWrite("locals", name, binding),
                    SlotWrite("local_dicts", name, mode="remove"),
                    SlotWrite("multi_dicts", name, mode="remove"))
        if list_binding is not None:
            return (SlotWrite("multi_dict_values", name, list_binding),
                    SlotWrite("module_values", name, UNRESOLVED),
                    SlotWrite("dict_values", name, mode="remove"))
        if dict_binding is not None:
            return (SlotWrite("dict_values", name, dict_binding),
                    SlotWrite("module_values", name, UNRESOLVED),
                    SlotWrite("multi_dict_values", name, mode="remove"))
        return (SlotWrite("module_values", name, binding),
                SlotWrite("dict_values", name, mode="remove"),
                SlotWrite("multi_dict_values", name, mode="remove"))
    if isinstance(target, ast.Tuple):
        # Tuple targets : `a, b = ...` -- chaque élément lié devient non
        # résolu, dans le scope local seulement.
        if not local_scope:
            return ()
        return tuple(SlotWrite("locals", elt.id, UNRESOLVED)
                     for elt in target.elts if isinstance(elt, ast.Name))
    if isinstance(target, ast.Attribute) and ctx.class_name:
        base = target.value
        if (isinstance(base, ast.Name) and base.id == "self"
                and binding.kind != "unresolved"):
            return (SlotWrite("class_attr_values", target.attr,
                               reorigin(binding, ctx),
                               mode="append",
                               class_name=ctx.class_name,
                               attr=target.attr),)
    return ()


# ---------------------------------------------------------------------------
# Tables de dictionnaires et de batteries
# ---------------------------------------------------------------------------

def _dict_table(dict_name: str, ctx: Ctx,
                dict_values: dict[str, dict[str, Binding]]
                ) -> dict[str, Binding] | None:
    """La TABLE d'un dictionnaire littéral, ou None.

    Un nom LOCAL (scalaire ou paramètre homonyme) MASQUE le dictionnaire
    global -- jamais de repli sur la table module (défaut 3, review PR
    #22800).
    """
    if dict_name in ctx.local_dicts:
        return ctx.local_dicts[dict_name]
    if (dict_name in ctx.locals
            or (ctx.func_params is not None and dict_name in ctx.func_params)):
        return None
    return dict_values.get(dict_name)


def multi_tables(name: str, ctx: Ctx,
                 multi_dict_values: dict[str, list[dict[str, Binding]]]
                 ) -> list[dict[str, Binding]] | None:
    """Tables d'une batterie désignée par `name`, ou None.

    Un nom LOCAL (scalaire, paramètre ou dictionnaire plat) MASQUE la
    batterie globale -- même doctrine que la clé de dictionnaire
    (défaut 3, review PR #22800) : jamais de repli silencieux sur la
    table module quand le nom est lié localement.
    """
    if name in ctx.multi_dicts:
        return ctx.multi_dicts[name]
    if (name in ctx.locals or name in ctx.local_dicts
            or (ctx.func_params is not None and name in ctx.func_params)):
        return None
    return multi_dict_values.get(name)


def indexed_tables(expr: ast.Subscript, ctx: Ctx,
                   multi_dict_values: dict[str, list[dict[str, Binding]]]
                   ) -> list[dict[str, Binding]] | None:
    """`BATTERY[0]["clé"]` : l'entrée désignée par un index entier
    littéral. Tout index dynamique reste non résolu (jamais devine)."""
    if not isinstance(expr.value, ast.Name):
        return None
    index = (expr.slice.value
             if isinstance(expr.slice, ast.Constant)
             and isinstance(expr.slice.value, int)
             and not isinstance(expr.slice.value, bool) else None)
    if index is None:
        return None
    tables = multi_tables(expr.value.id, ctx, multi_dict_values)
    if tables is None or not 0 <= index < len(tables):
        return None
    return [tables[index]]


# ---------------------------------------------------------------------------
# Stratégie de résolution d'une expression de modèle
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Resolution:
    """La DÉCISION de résolution d'une expression de modèle (pur).

    `kind` dit ce que l'organe doit faire :

    * `"evaluate"` : évaluer `binding` ;
    * `"evaluate_many"` : évaluer les `bindings` (une batterie) ;
    * `"resolve_name"` : résoudre le nom `name` ;
    * `"defer_self"` : différer `self.` + `attr` à la fin de la marche ;
    * `"unresolved"` : consigner la non-résolution `reason`.
    """
    kind: str
    binding: Binding | None = None
    bindings: tuple[Binding, ...] = ()
    name: str = ""
    attr: str = ""
    class_name: str = ""
    reason: str = ""


def _class_of(name: str, ctx: Ctx, class_infos: dict | None,
             module_instances: dict[str, str] | None) -> str | None:
    """Classe d'un NOM : instance typée, ou classe désignée par son nom.

    Un nom local qui masque une instance de module n'est PAS reporté en
    module : la locale prime (sémantique Python). Aucune instance non
    typée n'est devinée (cliquet de résolution bornée).
    """
    if name in ctx.local_instances:
        return ctx.local_instances[name]
    if module_instances and name in module_instances:
        if name not in ctx.locals:
            return module_instances[name]
        return None
    if class_infos and name in class_infos:
        return name
    return None


def class_attr_bindings(class_name: str, attr: str,
                        class_attr_values: dict[str, dict[str, list[Binding]]],
                        class_infos: dict | None = None) -> list[Binding]:
    """Bindings d'un attribut lu sur une instance ou sur la classe.

    L'ordre suit Python : attribut D'INSTANCE d'abord (``self.x =`` dans
    ``__init__`` ou dans une méthode), puis attribut de CLASSE (littéral
    du corps de la classe). `class_infos` porte les objets déjà lus par
    l'organe (champs `self_literals` et `class_literals`) : le module ne
    les modifie jamais.
    """
    out: list[Binding] = []
    info = class_infos.get(class_name) if class_infos else None
    if info is not None and attr in info.self_literals:
        out.append(info.self_literals[attr])
    out.extend(class_attr_values.get(class_name, {}).get(attr, []))
    if info is not None and attr in info.class_literals:
        out.append(info.class_literals[attr])
    return out


def plan_resolve_model_expr(node: ast.AST, ctx: Ctx, defer_self: bool,
                             class_attr_values: dict[str, dict[str, list[Binding]]],
                             dict_values: dict[str, dict[str, Binding]],
                             multi_dict_values: dict[str, list[dict[str, Binding]]],
                             class_infos: dict | None = None,
                             module_instances: dict[str, str] | None = None,
                             ) -> Resolution:
    """COMMENT une expression de modèle se résout (pur : aucun effet).

    L'organe passe les tables DÉJÀ LUES ; le module rend la stratégie. Le
    cas `self.X` se décide sur la table des attributs d'instance, le cas
    `d["clé"]` sur la table des dictionnaires, le cas `BATTERY[i]["clé"]`
    sur celle des batteries : aucune de ces tables n'est lue ailleurs que
    ici, donc aucune n'est dupliquée dans l'organe. Les attributs de
    classe (#32364) suivent la même règle : `self.X`, `Classe.X` et
    `instance.X` se résolvent si la classe est connue -- instance typée
    par une instanciation visible, ou classe désignée par son nom.
    """
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return Resolution("evaluate",
                          binding=Binding(node.value, "literal",
                                         f"litteral (cell {ctx.cell_index})",
                                         id(node)))
    if isinstance(node, ast.Name):
        return Resolution("resolve_name", name=node.id)
    if (isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name)
            and node.value.id == "self"):
        if defer_self and ctx.class_name:
            return Resolution("defer_self", attr=node.attr,
                              class_name=ctx.class_name)
        if ctx.class_name:
            bindings = class_attr_bindings(ctx.class_name, node.attr,
                                           class_attr_values, class_infos)
            if bindings:
                return Resolution("evaluate", binding=bindings[-1])
            return Resolution("unresolved", reason=f"self.{node.attr} non lie")
        return Resolution("unresolved", reason="self hors classe")
    if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
        # (#32364) ``bot.model`` / ``Classe.model`` : l'attribut se résout
        # si la CLASSE est connue -- instance typée ou classe désignée par
        # son nom. Une instance non typée reste non liée : pas de devinette.
        base = node.value.id
        class_name = _class_of(base, ctx, class_infos, module_instances)
        if class_name is None:
            return Resolution(
                "unresolved",
                reason=f"expression dynamique ({type(node).__name__})")
        bindings = class_attr_bindings(class_name, node.attr,
                                       class_attr_values, class_infos)
        if bindings:
            return Resolution("evaluate", binding=bindings[-1])
        return Resolution("unresolved",
                          reason=f"{base}.{node.attr} non lie")
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
        dict_name = node.value.id
        table = _dict_table(dict_name, ctx, dict_values)
        key = (node.slice.value if isinstance(node.slice, ast.Constant)
               and isinstance(node.slice.value, str) else None)
        if table is not None and key is not None and key in table:
            return Resolution("evaluate", binding=table[key])
        if key is not None:
            tables = multi_tables(dict_name, ctx, multi_dict_values)
            if tables:
                # Batterie `[{...}, {...}]` : chaque entrée est un tour de
                # boucle, donc un site atteignable (défaut mesuré : la
                # batterie retombait en `unresolved` et le modèle obsolète
                # qu'elle porte n'était JAMAIS accusé, #23387 point 3).
                return Resolution("evaluate_many",
                                  bindings=tuple(entry[key] for entry in tables
                                                 if key in entry))
        return Resolution("unresolved",
                          reason=f"cle {ast.dump(node.slice)[:40]} non resolue")
    if (isinstance(node, ast.Subscript)
            and isinstance(node.value, ast.Subscript)):
        # `BATTERY[0]["clé"]` : entrée désignée par un index littéral.
        tables = indexed_tables(node.value, ctx, multi_dict_values)
        key = (node.slice.value if isinstance(node.slice, ast.Constant)
               and isinstance(node.slice.value, str) else None)
        if tables is not None and key is not None:
            return Resolution("evaluate_many",
                              bindings=tuple(entry[key] for entry in tables
                                             if key in entry))
        return Resolution("unresolved",
                          reason=f"index {ast.dump(node.value)[:40]} non resolu")
    reason = ("f-string dynamique" if isinstance(node, ast.JoinedStr)
              else f"expression dynamique ({type(node).__name__})")
    return Resolution("unresolved", reason=reason)
