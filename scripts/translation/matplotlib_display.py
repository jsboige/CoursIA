"""Reconnaissance syntaxique conservatrice de libellés Matplotlib."""
from __future__ import annotations

import ast
from collections import Counter
from collections.abc import Callable


def displayable_ids(tree: ast.AST, mark: Callable[[ast.AST, set[int]], None]) -> set[int]:
    """Reconnaît certaines formes locales ; ne prouve pas les types à l'exécution."""
    if not isinstance(tree, ast.Module):
        return set()
    nodes = list(ast.walk(tree))
    # La réflexion permet de modifier indirectement les alias : refuser ces cellules.
    if any(isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
           and n.func.id in {"exec", "eval", "setattr", "globals", "locals", "vars"}
           for n in nodes):
        return set()
    imports: Counter[str] = Counter()
    stores: Counter[str] = Counter()
    mutations: set[str] = set()
    for node in nodes:
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            imports.update(alias.asname or alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
            stores[node.id] += 1
        elif isinstance(node, ast.arg):
            stores[node.arg] += 1
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            stores[node.name] += 1
        elif isinstance(node, ast.ExceptHandler) and node.name:
            stores[node.name] += 1
        elif (isinstance(node, ast.Attribute) and isinstance(node.ctx, (ast.Store, ast.Del))
              and isinstance(node.value, ast.Name)):
            mutations.add(node.value.id)
    aliases: dict[str, tuple[str, int]] = {}
    for stmt in tree.body:
        if isinstance(stmt, ast.Import):
            for alias in stmt.names:
                name = alias.asname
                if (name and imports[name] == 1 and not stores[name] and name not in mutations
                        and alias.name in {"matplotlib.pyplot", "matplotlib.patches"}):
                    aliases[name] = (alias.name, stmt.lineno)
    axes: dict[str, int] = {}
    figures: dict[str, int] = {}
    for stmt in tree.body:
        if (not isinstance(stmt, ast.Assign) or len(stmt.targets) != 1
                or not isinstance(stmt.targets[0], (ast.Tuple, ast.List))
                or len(stmt.targets[0].elts) != 2 or not isinstance(stmt.value, ast.Call)):
            continue
        func = stmt.value.func
        if (not isinstance(func, ast.Attribute) or func.attr != "subplots"
                or not isinstance(func.value, ast.Name)
                or func.value.id not in aliases
                or aliases[func.value.id][0] != "matplotlib.pyplot"
                or aliases[func.value.id][1] >= stmt.lineno):
            continue
        figure, axis = stmt.targets[0].elts
        if isinstance(figure, ast.Name) and stores[figure.id] == 1 and figure.id not in mutations:
            figures[figure.id] = stmt.lineno
        if isinstance(axis, ast.Name) and stores[axis.id] == 1 and axis.id not in mutations:
            axes[axis.id] = stmt.lineno
    displayable: set[int] = set()
    for node in nodes:
        if (not isinstance(node, ast.Call) or not isinstance(node.func, ast.Attribute)
                or not isinstance(node.func.value, ast.Name)
                or any(keyword.arg is None for keyword in node.keywords)):
            continue
        receiver, method = node.func.value.id, node.func.attr
        module, imported = aliases.get(receiver, ("", 0))
        pyplot = module == "matplotlib.pyplot" and imported < node.lineno
        patch = module == "matplotlib.patches" and imported < node.lineno and method == "Patch"
        if ((receiver in axes and axes[receiver] < node.lineno
             and method in {"set_title", "set_xlabel", "set_ylabel"})
                or (receiver in figures and figures[receiver] < node.lineno and method == "suptitle")
                or (pyplot and method in {"title", "xlabel", "ylabel", "suptitle"})):
            if node.args:
                mark(node.args[0], displayable)
        if patch or (pyplot and method in {"plot", "scatter", "bar", "hist"}):
            for keyword in node.keywords:
                if keyword.arg == "label":
                    mark(keyword.value, displayable)
    return displayable
