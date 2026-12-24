"""Structural signature of an elaborated type (#31773, points 1 and 2).

Why the printed type is not enough. The verdict gate compares what
``set_option pp.all true in #check @t`` prints on the entry file and on the
delivered one. Measured on Lean 4.33.0, that text says "same" for two
statements that are not the same, and "different" for two that are:

* ``match n with | 0 => True | _ => False`` and ``| 7 => True | …`` print the
  same type: the compiled ``match`` is a constant of the file, shown by its
  name (``t.match_1``), and the name does not move with the pattern;
* a long statement is cut by the printer (``pp.maxSteps``, ``pp.deepTerms``):
  a conjunction of 4096 facts whose last one changes prints twice as the same
  text ending in ``⋯``;
* a renamed bound variable prints another text for the same type.

So the type is also read as Lean holds it. The ``Lean`` code below walks the
expression and prints one line: a table of its distinct nodes. Bound variables
are indices, universe parameters are positions, ``mdata`` is dropped, and an
auxiliary constant that the FILE owns (a compiled ``match``) is replaced by its
content. Binder kinds stay: ``(n : Nat)`` turned into ``{n : Nat}`` is another
statement for whoever calls it. Two types with the same line are the same type
up to names; the line has no size limit and nothing in it is elided.

The code is appended AFTER the file and after every type probe, so it cannot
change what those probes print. It needs the constants of ``Lean`` itself, that
a file importing Mathlib has and a file importing nothing may not have: there,
no line comes out and the caller falls back to the printed text, which
``undecided_text`` then refuses when it holds a mark of the two holes above.

Stdlib only, like ``p4_final_verify``, its one caller.
"""

from __future__ import annotations

import re
from typing import Optional

_BEGIN = "COURSIA_TYPE_SIG_BEGIN_V1"
_LINE = "COURSIA_TYPE_SIG_V1"

_BEGIN_RE = re.compile(rf"^{_BEGIN}\r?$", re.M)
# The end mark is part of the shape: a line cut by a stopped run is no line.
_LINE_RE = re.compile(rf"^{_LINE} (\d+) (\d+\|.*\|END)\r?$", re.M)
_REFUSED_RE = re.compile(r"^COURSIA_TYPE_SIG_REFUSED_V1 (\d+) ([^\r\n]+)\r?$", re.M)
_ATTACHED_RE = re.compile(rf"\n{_LINE} (\d+\|.*\|END)\Z")

_LEAN_SOURCE = '''\
private structure CoursiaSigState where
  ids : Std.HashMap String Nat := {}
  memo : Std.HashMap Lean.ExprStructEq Nat := {}
  rows : Array String := #[]
private abbrev CoursiaSigM := StateT CoursiaSigState (Except String)
private def coursiaSigRow (row : String) : CoursiaSigM Nat := do
  let state ← get
  if let some id := state.ids.get? row then return id
  let id := state.rows.size
  set { state with ids := state.ids.insert row id, rows := state.rows.push row }
  return id
private partial def coursiaSigLevel : Lean.Level → Except String String
  | .zero => pure "0"
  | .succ l => return "S" ++ (← coursiaSigLevel l)
  | .max a b => return "M(" ++ (← coursiaSigLevel a) ++ "," ++ (← coursiaSigLevel b) ++ ")"
  | .imax a b => return "I(" ++ (← coursiaSigLevel a) ++ "," ++ (← coursiaSigLevel b) ++ ")"
  | .param (.num `coursia i) => pure ("u" ++ toString i)
  | _ => throw "level"
private def coursiaSigClosed (info : Lean.ConstantInfo) (e : Lean.Expr) : Lean.Expr :=
  e.instantiateLevelParams info.levelParams
    ((List.range info.levelParams.length).map fun i => .param (.num `coursia i))
private def coursiaSigBinder : Lean.BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"
private partial def coursiaSigExpr (env : Lean.Environment) (e : Lean.Expr) : CoursiaSigM Nat := do
  if let some id := (← get).memo.get? { val := e } then return id
  let go := coursiaSigExpr env
  let id ← match e with
    | .mdata _ b => go b
    | .bvar i => coursiaSigRow s!"b {i}"
    | .sort l => coursiaSigRow s!"s {← coursiaSigLevel l}"
    | .app f a => do coursiaSigRow s!"a {← go f} {← go a}"
    | .lam _ t b i => do coursiaSigRow s!"l{coursiaSigBinder i} {← go t} {← go b}"
    | .forallE _ t b i => do coursiaSigRow s!"p{coursiaSigBinder i} {← go t} {← go b}"
    | .letE _ t v b n => do coursiaSigRow s!"e{n} {← go t} {← go v} {← go b}"
    | .lit (.natVal n) => coursiaSigRow s!"n {n}"
    | .lit (.strVal t) => coursiaSigRow s!"t {t.quote}"
    | .proj n i b => do coursiaSigRow s!"j {n.toString.quote} {i} {← go b}"
    | .const n ls => do
      let ls ← ls.mapM fun l => (coursiaSigLevel l : Except String String)
      let own := (env.getModuleIdxFor? n).isNone &&
        (Lean.Meta.isMatcherCore env n || (Lean.privateToUserName n).isInternalDetail)
      let head ← if !own then pure s!"c {n.toString.quote}" else
        match env.find? n with
        | some (.defnInfo d) =>
          if d.safety != .safe then throw s!"unsafe auxiliary {n}"
          let info := Lean.ConstantInfo.defnInfo d
          pure s!"x{d.levelParams.length} {← go (coursiaSigClosed info d.type)} {← go (coursiaSigClosed info d.value)}"
        | some (.thmInfo d) =>
          pure s!"y{d.levelParams.length} {← go (coursiaSigClosed (.thmInfo d) d.type)}"
        | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) => pure s!"c {n.toString.quote}"
        | _ => throw s!"auxiliary {n}"
      coursiaSigRow (head ++ " [" ++ ",".intercalate ls ++ "]")
    | _ => throw "open term"
  modify fun state => { state with memo := state.memo.insert { val := e } id }
  return id
private def coursiaSigPrint (tag : Nat) (name : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  let some info := env.find? name | throwError "no constant"
  match (coursiaSigExpr env (coursiaSigClosed info info.type)).run {} with
  | .error why => IO.println s!"COURSIA_TYPE_SIG_REFUSED_V1 {tag} {why}"
  | .ok (_, state) => IO.println s!"COURSIA_TYPE_SIG_V1 {tag} {info.levelParams.length}|{";".intercalate state.rows.toList}|END"
'''


def section(probe_names: list) -> str:
    """Lean text that prints one signature line per name, in probe order."""
    return (
        f'#eval IO.println "{_BEGIN}"\n'
        + _LEAN_SOURCE
        + "".join(f"#eval coursiaSigPrint {tag} ``{name}\n"
                  for tag, name in enumerate(probe_names))
    )


def split(out: str) -> tuple:
    """``(what precedes the section, {tag: signature})`` for one run.

    The section starts at the FIRST begin mark: a file that printed one itself
    loses its probes with it and is refused by the reader of the first part.
    A tag printed twice with two values has no signature.
    """
    begin = _BEGIN_RE.search(out)
    if begin is None:
        return out, {}
    found: dict = {}
    for mark in _LINE_RE.finditer(out, begin.end()):
        found.setdefault(int(mark.group(1)), set()).add(mark.group(2))
    return out[: begin.start()], {
        tag: next(iter(values)) for tag, values in found.items()
        if len(values) == 1}


def refusals(out: str) -> dict[int, str]:
    """Read explicit Lean refusals only from the signature section."""
    begin = _BEGIN_RE.search(out)
    if begin is None:
        return {}
    result: dict[int, str] = {}
    for mark in _REFUSED_RE.finditer(out, begin.end()):
        result.setdefault(int(mark.group(1)), mark.group(2))
    return result


def attach(printed: str, signature: Optional[str]) -> str:
    """The output of one probe, its signature line last when there is one."""
    if signature is None:
        return printed
    return f"{printed.rstrip()}\n{_LINE} {signature}"


def detach(output: str) -> tuple:
    """``(printed text, signature or None)``: the reverse of ``attach``."""
    mark = _ATTACHED_RE.search(output or "")
    if mark is None:
        return output, None
    return output[: mark.start()], mark.group(1)


# What a printed type shows where it does not say everything: the ellipsis of
# the pretty printer, and the name of a compiled ``match``.
_UNDECIDED = (
    (re.compile("\u22ef"), "the printer cut the type (\u22ef)"),
    (re.compile(r"\.match_\d"),
     "the type names a compiled `match` without its content"),
)


def undecided_text(printed_type: str) -> Optional[str]:
    """Why two equal printed types may still differ, or ``None``.

    Read only when no signature came out: the text is then the whole evidence,
    and one of these marks means that it leaves something out.
    """
    for mark, cause in _UNDECIDED:
        if mark.search(printed_type):
            return f"{cause}, and Lean gave no signature"
    return None
