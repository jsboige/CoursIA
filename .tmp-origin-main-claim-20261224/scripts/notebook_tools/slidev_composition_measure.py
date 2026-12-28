#!/usr/bin/env python3
"""La couche de MESURE de la composition des slides (#26364, tranche T7).

`scripts/notebook_tools/scan_slidev_composition.py` (l'organe) parle au
navigateur : il stabilise la slide, évalue l'instrument JavaScript,
interroge le CDP, applique le pin de polices. Ce module ne parle à PERSONNE.
Il reçoit des textes et des structures DÉJÀ lues et rend des structures.

Ce que ce module décide
-----------------------
* le DÉCOUPE d'un deck en slides (`split_slides_source`,
  `slide_start_lines`) ;
* le VERDICT d'une slide mesurée (`build_slide_verdict`) ;
* les PRÉDICATS de composition (`content_overflow`, `occupation_flagged`) ;
* les EMPREINTES de rendu (`font_signature`, `rendering_conditions`) ;
* les ANNOTATIONS GitHub Actions (`github_annotations`) ;
* l'AGRÉGATION des polices rendues (`aggregate_platform_fonts`).

Ce qui reste dans l'organe
--------------------------
Les effets : la lecture du deck sur le disque, la stabilisation de la slide
dans le navigateur, les appels `page.evaluate` et CDP, l'application du pin
de polices, l'écriture du rapport JSON et les codes de sortie.

Un organe propose, il ne fait pas autorité : ce module ne rend AUCUN code de
sortie, n'écrit AUCUN fichier, ne lit AUCUNE horloge et ne parle à AUCUN
réseau. La flèche est à sens unique : l'organe importe ce module, ce module
n'importe jamais l'organe.

Deux des cinq fonctions visées par la tranche ne sont PAS pures et restent
donc dans l'organe, leur CŒUR pur étant ici :
* `measure_slide` — elle pilote le navigateur (stabilisation, `page.evaluate`,
  pin) ; son cœur pur, le VERDICT de la slide, est `build_slide_verdict` ;
* `rendered_fonts` — elle interroge le CDP ; son cœur pur, la recherche du
  nœud et l'agrégation des polices, est `find_node_by_id`, `text_node_ids`
  et `aggregate_platform_fonts`.

Les trois autres (`split_slides_source`, `occupation_flagged`,
`github_annotations`) sont purs : elles sont ICI, entières, avec leurs
dépendances (`content_overflow`, `CONTENT_TAGS`, `font_signature`).
"""

from __future__ import annotations

import hashlib
import json
from typing import Protocol


BORNE = "ADVISORY only — ne remplace pas le QA visuel humain pour la composition"


BORNE = "ADVISORY only — ne remplace pas le QA visuel humain pour la composition"


CONTENT_TAGS = {
    "P", "LI", "H1", "H2", "H3", "H4", "H5", "H6", "TD", "TH", "BLOCKQUOTE",
    "PRE", "CODE", "IMG", "SVG", "CANVAS", "VIDEO", "IFRAME", "SPAN",
    # Inline text tags. A link/emphasis cut at the canvas edge IS visible
    # when its text extends past the visible region -- issue #15664 founded
    # this gap with deck 05-theorie-des-jeux slide 10 where `EM > A > A > A`
    # (the per-notebook anchor line) overflowed by 1 px and was reported as
    # `container_only: true`. These inherit the bbox of their parent block in
    # normal flow, so adding them does NOT inflate `n_elem` for slides
    # already counted via their parent P/LI/EM — the counter-test in
    # `tests/test_slidev_canvas_contract.py` covers the regression risk.
    # `ABBR` is included because the deck-rendering layer uses it for
    # underlined glossary hits; without it, an inline abbreviation edge
    # cut would slip through.
    "A", "EM", "STRONG", "B", "I", "ABBR",
}


class CheminPosix(Protocol):
    """Ce que l'organe passe comme chemin de deck : un objet `Path`.

    Le module ne lit aucun fichier : il ne demande au chemin que sa forme
    POSIX (`as_posix`), celle qui figure dans les annotations GitHub.
    """

    def as_posix(self) -> str:
        ...


def split_slides_source(text: str) -> list[dict]:
    """Découpe slides.md en slides, fence-aware, avec lignes sources.

    Séparateurs = lignes `---` hors fences code. Les blocs entre séparateurs
    qui ne contiennent QUE du YAML (clé: valeur / commentaires) sont des
    frontmatter (globale ou par-slide), PAS des slides — une slide = premier
    bloc de contenu qui suit. Heuristique documentée : une slide dont tout le
    contenu ressemblerait à du YAML pur serait sautée (aucune dans le dépôt ;
    le désaccord de comptage vs nav.total est rapporté comme warning).

    Retourne [{no (1-based, aligné sur nav), start_line (1-based, première
    ligne non vide)}].
    """
    import re

    lines = text.split("\n")
    n = len(lines)
    fence = None
    seps = []  # 1-based line numbers of top-level '---'
    for i, line in enumerate(lines, 1):
        s = line.strip()
        if fence is not None:
            if s.startswith(fence):
                fence = None
            continue
        if s.startswith("```") or s.startswith("~~~"):
            fence = s[:3]
            continue
        if s == "---":
            seps.append(i)

    bounds = [0] + seps + [n + 1]
    blocks = []
    for k in range(len(bounds) - 1):
        a, b = bounds[k] + 1, bounds[k + 1] - 1
        blocks.append({
            "start": a,
            "lines": lines[a - 1:b] if a <= b else [],
        })

    yaml_re = re.compile(r"^\s*[A-Za-z_][\w\-]*\s*:")

    def is_yaml(block: dict) -> bool:
        ne = [l for l in block["lines"] if l.strip()]
        # un heading markdown `# X` + des puces ressemble lexicalement à du
        # YAML (commentaire + liste) — un VRAI frontmatter porte toujours au
        # moins une ligne `clé: valeur` (layout:, transition:, ...). Sans ça,
        # les 19 slides-divider du S3 étaient avalées comme frontmatter.
        if not any(yaml_re.match(l) for l in ne):
            return False
        return all(
            yaml_re.match(l) or l.strip().startswith("#") or l.lstrip().startswith("- ")
            for l in ne
        )

    slides: list[dict] = []
    for k, block in enumerate(blocks):
        if k == 0:
            continue  # avant le '---' d'ouverture : vide par convention
        if is_yaml(block):
            continue  # frontmatter (globale k==1 ou par-slide) : pas une slide
        if not any(l.strip() for l in block["lines"]):
            continue  # bloc vide entre séparateurs consécutifs
        start_line = next(
            i for i, l in enumerate(block["lines"], block["start"]) if l.strip()
        )
        slides.append({"no": len(slides) + 1, "start_line": start_line})
    return slides


def slide_start_lines(text: str) -> dict[int, int]:
    """no (1-based) -> ligne source de début de contenu. Vérifié par test."""
    return {s["no"]: s["start_line"] for s in split_slides_source(text)}


def content_overflow(r: dict) -> bool:
    """Un débordement est un défaut VISUEL seulement s'il coupe du contenu
    (texte, image, code). Un conteneur seul qui déborde (le classique
    `div.slidev-layout` à [0,0,980,587]) est une boîte CSS dont le dépassement
    n'est pas nécessairement visible — la slide n'est pas comptée.

    Les balises inline ``A``/``EM``/``STRONG``/``B``/``I``/``ABBR`` héritent
    en général de la bbox de leur bloc parent (P/LI/H*), donc l'ajouter ne
    change pas le verdict par slide — sauf quand le débordement touche
    l'inline lui-même (slide 10 @ #14888/#15661 deck 05-théorie-des-jeux :
    ``EM > A > A > A`` ancre multi-notebooks coupée à +1 px, rendue
    ``container_only: true`` alors que la coupure est techniquement réelle).
    """
    return any(h.get("tag") in CONTENT_TAGS for h in r.get("hors_canvas", []))


def occupation_flagged(r: dict, canvas_h: int) -> bool:
    """Composition déséquilibrée (image plaquée sur un bord / bande vide).

    Quatre formes calibrées par leurs faux négatifs (#13223) — un seuil qui
    n'attrape pas la slide à `gap_left_pct: 71.4` n'est pas un seuil, c'est un
    chemin de flagging mort. Un constat suffit, parmi :

      F1 — bande unilatérale marquée (gap >= 55 %) : slide 7 @ 166195bfc
            (gap_left_pct=71.4, gap_right_pct=2.0).
      F2 — bande modérée + décentrage (gap >= 40 % ET |offset| >= 25 %).
      F3 — image unique très décentrée (n_images==1 ET |offset| >= 30 %).
      F4 — régression préservée : gap >= 25 % + saturation verticale
            (débordement contenu ou content_bottom > 0.95*canvas_h). Couvre
            les compositions qui coupent réellement.

    Le seuil 55 % est volontairement plus strict que 40 % : il évite de
    ratisser les compositions « image centrée-légèrement décalée » qui ne
    sont pas un défaut de mise en page, tout en attrapant le cas fondateur.
    """
    occ = r.get("occupation")
    if not occ:
        return False
    gap_left = occ.get("gap_left_pct", 0)
    gap_right = occ.get("gap_right_pct", 0)
    offset = abs(occ.get("center_offset_pct", 0))
    n_images = occ.get("n_images", 0)
    # F1 — bande unilatérale marquée
    if gap_left >= 55 or gap_right >= 55:
        return True
    # F2 — bande modérée + décentrage cumulé
    if (gap_left >= 40 or gap_right >= 40) and offset >= 25:
        return True
    # F3 — image unique très décentrée (pas de dispersion pour s'auto-corriger)
    if n_images == 1 and offset >= 30:
        return True
    # F4 — ancienne forme préservée (gap >= 25 + saturation verticale)
    side_empty = gap_left > 25 or gap_right > 25
    if side_empty:
        overflow = content_overflow(r)
        bottom = occ.get("content_bottom", 0)
        if overflow or bottom > canvas_h * 0.95:
            return True
    return False


def _channel_signature_part(env: dict) -> dict:
    """Contribution d'un canal de polices (texte ou monospace) à l'empreinte.

    Les grandeurs qui décident de la hauteur d'un bloc : la pile déclarée,
    les familles résolues, et la hauteur de ligne intrinsèque mesurée. Un
    canal code/pre est un contributeur INDÉPENDANT du débordement : il doit
    entrer dans l'empreinte à part (reparation #24495, réserve du
    vérificateur — un bloc pre changeant de police monospace ne modifiait
    pas la signature).

    #24171 — la liste des familles résolues dépend du SYSTÈME : mesuré sans
    pin, même pile déclarée, Windows résout `Segoe UI`, `Calibri` et
    `Consolas` là où Linux n'en résout aucune. C'est voulu : cet écart est
    un signal de non-comparabilité, et `--pin-fonts` le supprime pour toute
    famille qu'il masque (servie par une police livrée, donc résolue
    partout). Une famille qu'aucune face du pin ne masque reste système des
    deux côtés : c'est une liste `shadow` à étendre, pas une empreinte à
    rétrécir.
    """
    resolved = sorted(
        f.get("name", "")
        for f in env.get("families", [])
        if f.get("resolved") and not f.get("generic")
    )
    return {
        "stack": env.get("declared_stack"),
        "resolved": resolved,
        "lh_normal": env.get("line_height_normal_stack_px"),
        "lh_real": env.get("line_height_real_px"),
        "size": env.get("font_size"),
        "lh": env.get("line_height"),
    }


def font_signature(font_env: dict) -> str:
    """Empreinte courte de l'environnement de polices d'un rendu.

    Cette estimation se limite à la slide où la sonde est prise ; son égalité ne prouve
    pas la comparabilité des rapports. La signature résume partiellement
    des blocs, pour le canal TEXTE et le canal MONOSPACE (code/pre) : les
    familles effectivement résolues et la hauteur de ligne intrinsèque
    mesurée. Elle inclut la pile déclarée et la taille de police : deux decks
    différents n'ont pas la même signature. Avant la reparation #24495, seul
    le canal texte entrait dans l'empreinte : un bloc code/pre changeant de
    police monospace ne modifiait pas la signature (collision).
    """
    if not font_env or font_env.get("error"):
        return "indisponible"
    mono = font_env.get("monospace")
    payload = {
        "text": _channel_signature_part(font_env),
        # None quand la slide ne porte aucun bloc code/pre : deux slides sans
        # code/pre partagent cette valeur ; une slide avec code/pre ne
        # collide plus avec elle.
        "monospace": _channel_signature_part(mono) if isinstance(mono, dict) else None,
    }
    blob = json.dumps(payload, ensure_ascii=False, sort_keys=True)
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()[:16]


def rendering_conditions(browser_version: str, canvas: list, fonts_by_slide: list,
                         font_pin: str | None = None) -> dict:
    """Empreinte indicative ; l'egalite ne garantit pas les fichiers de police."""
    payload = {"browser": browser_version, "canvas": canvas, "slides": fonts_by_slide}
    if font_pin:
        payload["font_pin"] = font_pin
    if not fonts_by_slide or any("error" in slide for slide in fonts_by_slide):
        signature = "indisponible"
    else:
        signature = hashlib.sha256(json.dumps(
            payload, ensure_ascii=False, sort_keys=True
        ).encode("utf-8")).hexdigest()
    borne = ("Des signatures differentes interdisent la comparaison directe ; "
             "leur egalite ne prouve pas l'identite des fichiers de polices "
             "ni des autres conditions de rendu.")
    if font_pin:
        borne = ("Sous --pin-fonts, les fichiers de polices SONT livres et verrouilles "
                 "par font_pin.signature : l'egalite de signature devient opposable, "
                 "borne connue (crenage, glyphes echappes) exclue. " + borne)
    return {**payload, "signature": signature, "borne": borne}


def github_annotations(report: dict, slides_md: Path) -> list[str]:
    """Rend les constats en ::warning file=,line= (format GitHub Actions)."""
    lines_by_slide = {int(k): v for k, v in (report.get("_slide_lines") or {}).items()}
    out: list[str] = []
    rel = slides_md.as_posix()
    for r in report.get("results", []):
        line = lines_by_slide.get(r["slide"], 1)
        head = (r.get("text_head") or "?")[:40].replace("\n", " ")
        if r.get("hors_canvas"):
            if content_overflow(r):
                for h in r.get("hors_canvas", [])[:3]:
                    out.append(
                        f"::warning file={rel},line={line}::[HORS_CANVAS] slide {r['slide']} ({head}) — "
                        f"{h['tag']}.{h['cls'][:30]} bbox={h['bbox']}"
                    )
            else:
                h = r["hors_canvas"][0]
                out.append(
                    f"::notice file={rel},line={line}::[HORS_CANVAS container-only] slide {r['slide']} ({head}) — "
                    f"boîte CSS {h['tag']}.{h['cls'][:30]} bbox={h['bbox']} sans contenu coupé"
                )
        for c in r.get("chevauchements", [])[:3]:
            out.append(
                f"::warning file={rel},line={line}::[CHEVAUCHEMENT] slide {r['slide']} ({head}) — "
                f"{c['a']} × {c['b']} overlap={c['overlap']}px element_overlap={c.get('element_overlap')}px"
            )
        # #16188 — porte de confirmation élément (#15695/#15877) : signaler
        # les paires Range×Range éteintes par boîtes élément disjointes
        # (chevauchement-fantôme : graze Range ~1.2 px, boîtes disjointes).
        # `::notice` non bloquant, agrégé par slide.
        eteints = r.get("chevauchements_eteints", [])
        if eteints:
            out.append(
                f"::notice file={rel},line={line}::[CHEVAUCHEMENT-FANTOME] slide {r['slide']} ({head}) — "
                f"{len(eteints)} effleurement(s) Range éteint(s) par la confirmation élément — "
                f"boîtes élément disjointes, rien à l'écran"
            )
        for rv in r.get("recouvrements", [])[:3]:
            out.append(
                f"::warning file={rel},line={line}::[RECOUVREMENT-TEXTE-IMAGE] slide {r['slide']} — "
                f"«{rv['texte'][:40]}» repeint par {rv['image']} "
                f"overlap={rv['overlap']}px alpha={rv['alpha_zone']} "
                f"texte_bbox={rv['texte_bbox']} img_rendu={rv['image_bbox_rendu']}"
            )
        if occupation_flagged(r, report["canvas"][1]):
            occ = r["occupation"]
            out.append(
                f"::warning file={rel},line={line}::[OCCUPATION] slide {r['slide']} ({head}) — "
                f"gap_left={occ['gap_left_pct']}% gap_right={occ['gap_right_pct']}% bottom={occ.get('content_bottom')}/{report['canvas'][1]}"
            )
    # #24171 — estimation sur une seule slide (la dernière visitée). La
    # notice est non bloquante et nomme ce qui a été mesuré, y compris
    # l'absence de mesure (une ignorance nommée vaut mieux qu'un silence).
    fe = report.get("font_environment") or {}
    pin = report.get("font_pin") or {}
    sig = report.get("font_signature") or font_signature(fe)
    if not fe:
        out.append(
            f"::notice file={rel}::[ENVIRONNEMENT-POLICES] signature={sig} — "
            "sonde d'environnement de polices non exécutée : la comparabilité "
            "des compteurs de ce deck avec un autre rendu est inconnue"
        )
    elif fe.get("error"):
        out.append(
            f"::notice file={rel}::[ENVIRONNEMENT-POLICES] signature={sig} — "
            f"sonde de polices en erreur ({fe['error']}) : la comparabilité "
            "des compteurs de ce deck avec un autre rendu est inconnue"
        )
    else:
        resolved = [
            f.get("name")
            for f in fe.get("families", [])
            if f.get("resolved") and not f.get("generic")
        ]
        # Sous pin, la phrase de non-comparabilité serait fausse : c'est
        # précisément ce que le pin achète (largeurs à 0,06 % près entre
        # Windows et Linux, mesuré sur vingt chaînes et trois familles).
        verdict = (
            "mesure épinglée : ces compteurs se comparent à un rendu pris sous le même pin"
            if pin.get("enabled") and pin.get("applied") else
            "les compteurs de ce deck ne sont pas comparables à un rendu fait sur une autre machine"
        )
        out.append(
            f"::notice file={rel}::[ENVIRONNEMENT-POLICES] signature={sig} — "
            f"familles détectées sur la slide sondée : {', '.join(resolved) or 'aucune (repli sur une police générique)'} ; "
            f"hauteur de ligne intrinsèque {fe.get('line_height_normal_stack_px')}px "
            f"(delta vs police générique {fe.get('line_height_delta_px')}px) — "
            + verdict
        )
    if pin.get("enabled"):
        where = f"::notice file={rel}::" if pin.get("verified") else f"::warning file={rel}::"
        served = sorted({e["family"] for e in pin.get("escaped", [])})
        out.append(
            where + f"[PIN-POLICES] signature {pin.get('signature', '')[:12]} — "
            + ("aucun glyphe servi par une police système"
               if pin.get("verified") else
               f"{len(served)} police(s) système ont servi des glyphes : {', '.join(served)} "
               "(voir font_pin.escaped)")
        )
    out.append(f"::notice file={rel}::Plancher mécanique advisory ({BORNE})")
    return out


def build_slide_verdict(raw: dict | None, slide_idx: int, text_head: str,
                         canvas_w: int, canvas_h: int) -> dict:
    """Le VERDICT d'une slide, à partir de sa MESURE brute.

    La mesure brute est le dictionnaire rendu par l'instrument JavaScript
    (`horsCanvas`, `chevauchements`, `chevauchementsEteints`, `recouvrements`,
    `occupation`) ; le verdict est sa forme LUE : mêmes clés, mêmes valeurs,
    plus `container_only` — qui décide si le débordement coupe du CONTENU
    (`content_overflow`) ou seulement une boîte CSS.

    `raw` vaut None quand l'instrument n'a pas trouvé `#slide-content` : le
    verdict est alors l'erreur nommée, jamais un silence.
    """
    if raw is None:
        return {"slide": slide_idx, "error": "no #slide-content"}

    hors = raw.get("horsCanvas", [])
    return {
        "slide": slide_idx,
        "text_head": text_head,
        "canvas": [canvas_w, canvas_h],
        "hors_canvas": hors,
        "container_only": bool(hors) and not any(
            h.get("tag") in CONTENT_TAGS for h in hors),
        "chevauchements": raw.get("chevauchements", []),
        # #16188 — porte de confirmation élément (#15695/#15877) maintenant
        # observable : champ exposé pour que github_annotations puisse émettre
        # `::notice [CHEVAUCHEMENT-FANTOME]` au lieu de `continue` silencieux.
        "chevauchements_eteints": raw.get("chevauchementsEteints", []),
        "recouvrements": raw.get("recouvrements", []),
        "occupation": raw.get("occupation"),
    }


def find_node_by_id(root: dict, node_id: int) -> dict | None:
    """Le nœud de l'arbre DOM qui porte cet identifiant (None sinon)."""
    if root.get("nodeId") == node_id:
        return root
    for child in root.get("children", []):
        found = find_node_by_id(child, node_id)
        if found:
            return found
    return None


def text_node_ids(node: dict) -> list[int]:
    """Les identifiants des nœuds TEXTE non vides, dans l'ordre du document.

    Un nœud texte sans `nodeId` fait lever l'exception : l'organe la rend
    nommée (`{"error": …}`), jamais silencieuse.
    """
    text_nodes: list[int] = []

    def visit(noeud: dict) -> None:
        if noeud.get("nodeType") == 3 and noeud.get("nodeValue", "").strip():
            text_nodes.append(noeud["nodeId"])
        for child in noeud.get("children", []):
            visit(child)

    visit(node)
    return text_nodes


def aggregate_platform_fonts(fonts_par_noeud: list[list[dict]]) -> list[dict]:
    """Les polices rendues, fusionnées par famille et triées.

    CDP donne, pour un nœud, une liste de polices et leur nombre de glyphes ;
    deux nœuds peuvent servir la même police : le compte est alors ADDÉ.
    L'ordre de sortie est celui du tri du triplet
    (famille, postscript, custom) : c'est une sortie observable.
    """
    fonts: dict[tuple, int] = {}
    for liste in fonts_par_noeud:
        for font in liste:
            key = (font["familyName"], font.get("postScriptName", ""),
                   font["isCustomFont"])
            fonts[key] = fonts.get(key, 0) + font["glyphCount"]
    return [
        {"family": family, "postscript": postscript, "custom": custom,
         "glyphs": count}
        for (family, postscript, custom), count in sorted(fonts.items())
    ]
