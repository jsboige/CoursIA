#!/usr/bin/env python3
"""
scan_slidev_composition.py — garde-fou CI de composition des slides.

Mesure rendue (Playwright headless) sur un deck Slidev servi en dev mode
(expose window.__slidev__.nav). 4 signaux (cf issues #11923, #15351) :

  1. HORS_CANVAS — élément dont la bbox dépasse le canvas déclaré (défaut 980×552).

  2. CHEVAUCHEMENT (sur glyphes, texte × texte) — deux
     Range.selectNodeContents() qui s'intersectent de plus de 1 px dans les
     deux axes. Mesure sur les glyphes (jamais les boîtes), pour éviter le
     faux-positif du pattern overlay (boîte LI pleine largeur qui croise une
     image posée à droite).

  3. OCCUPATION (sur images) — bande latérale sans image (> 25 % de la
     largeur du canvas) PENDANT que la colonne centrale sature (débordement
     bas ou bord frôlé). Le cas fondateur : slide 5 S3-acculturation
     @ 6cabc826b (img_006 + 2 logos en flux au centre, tiers droit vide).

  4. RECOUVREMENT TEXTE × IMAGE (#15351) — du texte dont les glyphes sont
     repeints par une image peinte AU-DESSUS de lui. Prédicat en 4
     exigences : (a) bbox par nœud textuel (Range.getClientRects du Text
     node, pas la boîte du bloc) ; (b) bbox du CONTENU RENDU de l'image
     (naturalWidth/Height + object-fit/object-position — sous
     object-contain la boîte peut être bien plus large que l'image peinte) ;
     (c) image peinte au-dessus seulement (elementFromPoint sur 5 points de
     l'intersection, fallback ordre DOM/z-index) — une image DERRIÈRE le
     texte est le layout image-overlay voulu par la convention #221, pas un
     défaut ; (d) opacité effective : tout JPEG est opaque, un PNG n'est
     exempté que sur alpha effectivement présent dans la sous-zone
     intersectée (échantillonnage canvas 32×32 ; erreur canvas → opaque,
     fail-closed). Cas fondateur : PR #15224 @ 7f7b346f, slides /5 /7 /23 —
     w-[600px] right-[20px] repeint les glyphes sous lui alors que le
     scanner rendait « occupation 6 → 0 ». ADVISORY : ce signal ne modifie
     pas le code retour tant que le taux de faux positifs n'est pas mesuré
     sur les decks existants.

  5. ENVIRONNEMENT DE POLICES (diagnostic, #24171) — le rendu Slidev ne
     dépend que des polices SYSTÈME (aucune @font-face dans slides/) : la
     hauteur des blocs de texte, donc le compteur HORS_CANVAS, dépend de la
     machine qui rend. La sonde historique `font_signature` ne porte que sur un
     élément de texte et un bloc de code du deck et ne prouve pas la
     comparabilité. Le relevé `rendering_conditions` utilise CDP pour identifier
     les polices des glyphes effectivement rendus par slide, avec version
     navigateur et canvas. Son empreinte est indicative : les noms ne garantissent
     pas l’identité des fichiers de polices. Diagnostic sans effet sur les
     compteurs ni sur le code retour.

  6. PIN DE POLICES (`--pin-fonts`, #24171) — les compteurs dérivent des
     largeurs de glyphes et des hauteurs de ligne, donc des polices SYSTÈME
     de la machine qui mesure. Sous le drapeau, chaque famille système est
     remplacée par une police LIVRÉE (`slidev_font_pin.py`, `fonts/`) de
     métriques réglées sur la référence Windows : deux machines mesurent le
     même rendu. Le pin est vérifié AVANT tout navigateur ; inapplicable
     (polices absentes ou altérées), le scan rend 3 sans rien mesurer. Les
     glyphes qu'une police système a quand même servis sont nommés dans
     `font_pin.escaped`. La sonde d'environnement passe APRÈS le balayage
     des slides, quand le surligneur a monté ses blocs et que les génériques
     de tout le deck sont réparés.

Le rendu est ADVISORY — il ne remplace pas le QA visuel humain pour la
composition esthétique. Cette borne est imprimée à chaque invocation.

Anti-pièges (tous payés, cf #11923) :
  - Navigation par window.__slidev__.nav.go(i) (pas keyboard) ;
  - Stabilisation DOM avant mesure : currentSlideNo == i ET innerText stable
    sur 2 polls — pendant une transition, #slide-content first-match peut
    être la slide SORTANTE (défaut v1 : titre figé « Intelligence(s) » sur
    93 mesures, cf instrument-must-name-what-it-measured) ;
  - name-what-measured : chaque verdict porte text_head (60 premiers chars) ;
    une série de text_head identiques = avertissement STALE_STREAK ;
  - Le canvas par défaut est 980×552, lu du headmatter, jamais supposé ;
  - file=,line= mappés sur la ligne source de la slide (splitter fence-aware).

Usage :
    # 1. Démarrer le serveur (dans un autre terminal) :
    cd slides/S3-acculturation
    cp slides.md dev.md             # slidev dev cherche dev.md dans le cwd
    npx slidev dev.md --port 8767 --open false

    # 2. Lancer l'instrument :
    python scripts/notebook_tools/scan_slidev_composition.py \\
        --url http://localhost:8767/ \\
        --slides-md slides/S3-acculturation/slides.md \\
        --baseline-slide 5 --baseline-commit 6cabc826b

    # Mode annotations CI (GitHub Actions ::warning, file=,line=) :
    python scripts/notebook_tools/scan_slidev_composition.py ... --github-annotations

Sortie : JSON sur stdout, code retour 0 (RAS) / 1 (constats) / 2 (contrôle
positif raté — instrument cassé, à ne pas merger).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

# #26364 (tranche T7) : la COUCHE DE MESURE sort dans
# `scripts/notebook_tools/slidev_composition_measure.py`, un module NEUF
# et PUR : l'organe parle au navigateur (Playwright, CDP), le module
# décide. Les noms extraits restent accessibles depuis l'organe : rien ne
# change pour les scripts qui l'importent (`scan_slidev_gap_report.py`,
# les tests unitaires des heuristiques).
if __package__:
    from .slidev_composition_measure import (
        BORNE,
        CONTENT_TAGS,
        _channel_signature_part,
        aggregate_platform_fonts,
        build_slide_verdict,
        content_overflow,
        find_node_by_id,
        font_signature,
        github_annotations,
        occupation_flagged,
        split_slides_source,
        text_node_ids,
    )
else:
    from slidev_composition_measure import (
        BORNE,
        CONTENT_TAGS,
        _channel_signature_part,
        aggregate_platform_fonts,
        build_slide_verdict,
        content_overflow,
        find_node_by_id,
        font_signature,
        github_annotations,
        occupation_flagged,
        split_slides_source,
        text_node_ids,
    )


CANVAS_DEFAULT = (980, 552)

FONT_DEPENDENCY = (
    "Les compteurs de ce rapport dependent des polices SYSTEME de la machine "
    "qui a rendu le deck (aucune @font-face dans slides/) : la hauteur des "
    "blocs de texte, donc HORS_CANVAS, varie d'une machine a l'autre. "
    "La signature historique ne couvre qu'un element de texte et un bloc de "
    "code du deck. Consulter "
    "rendering_conditions ; une empreinte egale ne prouve pas la comparabilite."
)

FONT_PIN_DEPENDENCY = (
    "Mesure EPINGLEE (--pin-fonts, #24171) : les polices systeme sont remplacees "
    "par les polices livrees dans scripts/notebook_tools/fonts/, reglees sur la "
    "reference Windows (Segoe UI / Cascadia Code / Georgia), et le navigateur est "
    "lance avec font_pin.launch_args (sans hinting : sous Linux, il arrondirait "
    "les avancees de glyphes au pixel). Sous pin, une machine Windows et une "
    "machine Linux rendent un meme deck avec les memes boites de ligne et des "
    "largeurs de glyphes a 0,06 % pres (mesure). Ce que le pin ne restitue pas "
    "(crenage, glyphes hors couverture) est liste dans font_pin.escaped et "
    "font_pin.borne."
)


def parse_headmatter_canvas(slides_md: Path) -> tuple[int, int]:
    """Lit canvasWidth/canvasHeight/aspectRatio du headmatter. DEFAULT = 980×552."""
    text = slides_md.read_text(encoding="utf-8", errors="replace").split("---", 2)
    if len(text) < 3:
        return CANVAS_DEFAULT
    head = text[1]
    canvas_w = CANVAS_DEFAULT[0]
    canvas_h = CANVAS_DEFAULT[1]
    for line in head.splitlines():
        s = line.strip()
        if s.startswith("canvasWidth:"):
            try:
                canvas_w = int(s.split(":", 1)[1].strip())
            except ValueError:
                pass
        elif s.startswith("canvasHeight:"):
            try:
                canvas_h = int(s.split(":", 1)[1].strip())
            except ValueError:
                pass
        elif s.startswith("aspectRatio:"):
            try:
                parts = s.split(":", 1)[1].strip().split("/")
                canvas_w = int(parts[0])
                canvas_h = int(parts[1]) if len(parts) > 1 else 9
            except (ValueError, IndexError):
                pass
    return canvas_w, canvas_h


def slide_start_lines(text: str) -> dict[int, int]:
    """no (1-based) -> ligne source de début de contenu. Vérifié par test."""
    return {s["no"]: s["start_line"] for s in split_slides_source(text)}


_READ_STATE_JS = """() => {
    const el = document.querySelector('#slide-content');
    return {
        cur: window.__slidev__?.nav?.currentSlideNo ?? null,
        present: !!el,
        digest: el ? [el.innerText.length, Array.from(el.innerText).slice(0, 60).join('')] : null,
    };
}"""


# Sonde d'environnement de polices (#24171). Mesure au RENDU ce qui decide
# de la hauteur des blocs de texte — donc du compteur HORS_CANVAS.
#
# Detecte de police systeme : la largeur d'une chaine de reference sous
# `40px "<famille>"` est comparee a la largeur sous une famille INEXISTANTE
# (le navigateur retombe alors sur sa police par defaut). Famille absente ->
# meme largeur que la sonde -> non resolue. Famille presente -> largeur
# differente. Les familles generiques (sans-serif, serif...) sont marquees
# comme telles : elles ne sont pas testables par cette methode.
#
# Le test est valide sur la largeur ET sur la hauteur de ligne : la hauteur
# d'une boite de texte a `line-height: normal` est la metrique intrinsique
# de la police — c'est elle qui differe d'une machine a l'autre.
_FONT_ENV_JS = """() => {
    try {
        const REF = 'Hxg 0123 Il1 mWw@';
        const PX = 40;
        const GENERIC = /^(monospace|serif|sans-serif|sans serif|cursive|fantasy|system-ui|ui-serif|ui-sans-serif|ui-monospace|ui-rounded|math|emoji|fangsong)$/i;

        const root = document.querySelector('#slide-content');
        // Canal TEXTE : le premier element de texte de la slide.
        const textSample = root
            ? root.querySelector('p, li, h1, h2, h3, h4, blockquote, td, th')
            : null;
        // Canal MONOSPACE : un bloc code/pre est un contributeur INDEPENDANT
        // de la hauteur HORS_CANVAS (la ligne d'un bloc pre depend de la
        // police monospace resolue). Sans sonde dediee, la signature reste
        // aveugle a ce canal : deux rendus texte-identiques, monospace
        // different, collident (reparation #24495, reserve du verificateur).
        const monoSample = root
            ? root.querySelector('pre, code')
            : null;

        // La police par defaut du navigateur : une famille inexistante y
        // retombe. C'est la reference de comparaison.
        function widthUnder(family) {
            const c = document.createElement('canvas');
            const g = c.getContext('2d');
            g.font = '10px sans-serif';
            g.font = PX + 'px ' + family;
            const applied = g.font || '';
            const ok = applied.indexOf(String(PX) + 'px') === 0;
            const w = g.measureText(REF).width;
            return { width: Math.round(w * 100) / 100, applied: applied, ok: ok };
        }

        // Hauteur d'une boite de texte (la metrique qui porte HORS_CANVAS).
        function lineBoxHeight(family, size, lh) {
            const d = document.createElement('div');
            d.style.position = 'absolute';
            d.style.left = '-99999px';
            d.style.top = '0';
            d.style.visibility = 'hidden';
            d.style.width = '600px';
            d.style.whiteSpace = 'nowrap';
            d.style.fontFamily = family;
            d.style.fontSize = size;
            d.style.lineHeight = lh;
            d.style.fontWeight = '400';
            d.textContent = REF;
            document.body.appendChild(d);
            const h = d.getBoundingClientRect().height;
            document.body.removeChild(d);
            return Math.round(h * 100) / 100;
        }

        // Mesure l'environnement de polices d'UN element : pile declaree,
        // familles resolues, hauteur de ligne intrinque. Reutilise pour le
        // canal TEXTE et le canal MONOSPACE (deux canaux, deux mesures).
        function measureEnv(el) {
            const cs = el ? getComputedStyle(el) : null;
            const declared = cs ? (cs.fontFamily || '') : '';
            const fontSize = cs ? cs.fontSize : null;
            const lineHeight = cs ? cs.lineHeight : null;
            const fontWeight = cs ? cs.fontWeight : null;

            const probe = widthUnder('__coursia_sonde_police_inexistante__');
            const defaultWidth = probe.width;

            const seen = {};
            const families = [];
            declared.split(',').forEach(function (raw) {
                const name = raw.trim().replace(/^["']/, '').replace(/["']$/, '').trim();
                if (!name) return;
                const key = name.toLowerCase();
                if (seen[key]) return;
                seen[key] = true;
                const m = widthUnder('"' + name.replace(/"/g, '') + '"');
                const generic = GENERIC.test(name);
                families.push({
                    name: name,
                    width_px: m.width,
                    // resolue = la largeur differe de la police par defaut.
                    resolved: generic ? null : (m.ok && Math.abs(m.width - defaultWidth) > 0.01),
                    generic: generic,
                    probe_ok: m.ok,
                });
            });

            const stack = declared || 'sans-serif';
            const lhStackNormal = lineBoxHeight(stack, '16px', 'normal');
            const lhGenericNormal = lineBoxHeight('sans-serif', '16px', 'normal');
            const lhReal = lineBoxHeight(stack, fontSize || '16px', lineHeight || 'normal');

            return {
                declared_stack: declared || null,
                sampled_element: el ? el.tagName : null,
                font_size: fontSize,
                line_height: lineHeight,
                font_weight: fontWeight,
                default_width_px: defaultWidth,
                probe_ok: probe.ok,
                families: families,
                line_height_normal_stack_px: lhStackNormal,
                line_height_normal_generic_px: lhGenericNormal,
                line_height_delta_px: Math.round((lhStackNormal - lhGenericNormal) * 100) / 100,
                line_height_real_px: lhReal,
            };
        }

        const textEnv = measureEnv(textSample);
        const monoEnv = measureEnv(monoSample);

        return {
            // Canal TEXTE a la racine (compatibilite des lecteurs existants).
            declared_stack: textEnv.declared_stack,
            sampled_element: textEnv.sampled_element,
            font_size: textEnv.font_size,
            line_height: textEnv.line_height,
            font_weight: textEnv.font_weight,
            default_width_px: textEnv.default_width_px,
            probe_ok: textEnv.probe_ok,
            generic_width_px: {
                monospace: widthUnder('monospace').width,
                serif: widthUnder('serif').width,
                sans_serif: widthUnder('sans-serif').width,
            },
            families: textEnv.families,
            line_height_normal_stack_px: textEnv.line_height_normal_stack_px,
            line_height_normal_generic_px: textEnv.line_height_normal_generic_px,
            line_height_delta_px: textEnv.line_height_delta_px,
            line_height_real_px: textEnv.line_height_real_px,
            // NOUVEAU : canal MONOSPACE (code/pre), sonde a part. null quand
            // la slide ne porte aucun bloc code/pre. Entre dans la signature.
            monospace: monoSample ? monoEnv : null,
        };
    } catch (e) {
        return { error: 'sonde de polices : ' + (e && e.message ? e.message : String(e)) };
    }
}"""


def probe_font_environment(page) -> dict:
    """Estime l'environnement de polices d'un élément de texte et d'un bloc code.

    ADVISORY : n'entre dans aucun compteur, ne modifie pas le code retour.
    Retourne un dict `{"error": ...}` si la sonde n'a pas pu aboutir — l'ignorance
    est alors nommée, jamais silencieuse.

    #24171 — la sonde lit le PREMIER élément de texte et le PREMIER `pre, code`
    de `#slide-content` dans l'ordre du document. Slidev y garde le deck ENTIER
    (`#slideshow` → un `.slidev-page` par slide, une seule affichée, les autres
    `display:none`) : l'élément lu appartient donc à la première slide qui en
    porte un, PAS à la slide courante — et le `pre` peut être sur une page
    cachée, ce qui ne gêne pas la mesure (pile déclarée et métriques, pas des
    boîtes rendues). La sonde passe APRÈS le balayage : le surligneur monte ses
    blocs ~2,6 s après le chargement (mesuré), et sous pin la réparation des
    génériques se fait pendant le balayage.
    """
    env = page.evaluate(_FONT_ENV_JS)
    if not isinstance(env, dict):
        return {"error": "sonde de polices : retour inattendu"}
    return env


def rendered_fonts(cdp) -> dict:
    """Releve les polices utilisees par les noeuds texte du contenu courant.

    CDP donne les noms et le nombre de glyphes, pas les octets des fichiers :
    deux releves identiques ne prouvent donc pas l'identite des polices.
    """
    try:
        root = cdp.send("DOM.getDocument", {"depth": -1})["root"]
        content_id = cdp.send("DOM.querySelector", {
            "nodeId": root["nodeId"], "selector": "#slide-content"
        })["nodeId"]
        if not content_id:
            return {"error": "contenu de slide absent"}

        # #26364 — la recherche du nœud et l'agrégation des polices sont
        # PURES : elles sont dans le module. L'organe garde les appels CDP.
        content = find_node_by_id(root, content_id)
        if content is None:
            return {"error": "arbre DOM incomplet"}
        fonts_par_noeud = [
            cdp.send("CSS.getPlatformFontsForNode", {"nodeId": node_id})["fonts"]
            for node_id in text_node_ids(content)
        ]
        return {"fonts": aggregate_platform_fonts(fonts_par_noeud)}
    except Exception as exc:
        return {"error": str(exc)}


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


def wait_slide_stable(page, target: int, timeout_ms: int = 6000, poll_ms: int = 250) -> dict:
    """Attend que la slide `target` soit courante ET que son DOM soit stable.

    Stabilité = même digest (longueur innerText + 60 premiers chars) sur deux
    polls consécutifs. Pendant une transition Slidev, #slide-content peut
    être la slide sortante (first-match DOM) — mesurer à ce moment-là
    attribue les constats à la mauvaise slide (défaut v1).
    """
    import time

    deadline = time.time() + timeout_ms / 1000
    last = None
    stable_since = None
    while time.time() < deadline:
        st = page.evaluate(_READ_STATE_JS)
        if st["cur"] == target and st["present"]:
            if last is not None and st["digest"] == last:
                if stable_since is None:
                    stable_since = time.time()
                if time.time() - stable_since >= poll_ms / 1000:
                    return st
            else:
                stable_since = None
            last = st["digest"]
        else:
            last = None
            stable_since = None
        page.wait_for_timeout(poll_ms)
    return {"cur": None, "present": False, "digest": None, "timeout": True}


def measure_slide(page, slide_idx: int, canvas_w: int, canvas_h: int, font_pin=None) -> dict:
    """Mesure les 3 signaux sur la slide courante stabilisée. Retourne un dict verdict."""
    state = wait_slide_stable(page, slide_idx)
    if state.get("timeout") or not state.get("present"):
        return {"slide": slide_idx, "error": f"slide {slide_idx} non stabilisée (cur={state.get('cur')})"}
    # #24171 — les piles à générique en tête (sans-serif, monospace…) ne peuvent
    # pas être masquées par @font-face : on les répare en style inline AVANT la
    # mesure. Le remplacement est synchrone (les faces du pin sont déjà chargées).
    # `#slide-content` porte le deck entier : le premier passage répare tout,
    # celui-ci ne rattrape que ce que le deck a recréé depuis.
    if font_pin is not None:
        font_pin.apply(page)

    text_head = page.evaluate(
        """() => (document.querySelector('#slide-content')?.innerText || '')
                  .replace(/\\s+/g, ' ').slice(0, 60)"""
    )

    raw = page.evaluate(
        """([canvasW, canvasH]) => {
            const root = document.querySelector('#slide-content');
            if (!root) return null;

            // --- HORS_CANVAS ---
            const horsCanvas = [];
            root.querySelectorAll('*').forEach(el => {
                if (el.offsetParent === null) return;
                const r = el.getBoundingClientRect();
                if (r.width < 1 || r.height < 1) return;
                const overflowBottom = r.bottom > canvasH + 0.5;
                const overflowRight  = r.right  > canvasW + 0.5;
                const overflowTop    = r.top    < -0.5;
                const overflowLeft   = r.left   < -0.5;
                if (overflowBottom || overflowRight || overflowTop || overflowLeft) {
                    horsCanvas.push({
                        tag: el.tagName,
                        cls: (el.className || '').toString().slice(0, 80),
                        bbox: [Math.round(r.left), Math.round(r.top),
                               Math.round(r.right), Math.round(r.bottom)],
                    });
                }
            });

            // --- CHEVAUCHEMENT (sur glyphes via Range, texte × texte) ---
            // Les <img> n'y participent pas : un <img> est un void element
            // (jamais de firstChild) et le garde ci-dessous l'excluait de
            // fait depuis la v1 — le texte × image a son propre prédicat
            // (RECOUVREMENT ci-après), qui mesure le contenu rendu et
            // l'ordre de peinture au lieu de la boîte élément naïve.
            const chevauchements = [];
            // #16188 — porte de confirmation élément : on compte les paires éteintes
            // (Range chevauche mais boîtes élément disjointes) au lieu de `continue` muet.
            const chevauchementsEteints = [];
            const textEls = Array.from(
                root.querySelectorAll('h1, h2, h3, h4, p, li, blockquote, td, th')
            );

            function glyphBBox(el) {
                if (!el.firstChild) return null;
                if (el.tagName === 'IMG') {
                    const r = el.getBoundingClientRect();
                    return { left: r.left, top: r.top, right: r.right, bottom: r.bottom };
                }
                const range = document.createRange();
                try {
                    range.selectNodeContents(el);
                } catch (e) {
                    return null;
                }
                const rects = range.getClientRects();
                if (rects.length === 0) return null;
                let L = rects[0].left, T = rects[0].top, R = rects[0].right, B = rects[0].bottom;
                for (let i = 1; i < rects.length; i++) {
                    const r = rects[i];
                    if (r.left   < L) L = r.left;
                    if (r.top    < T) T = r.top;
                    if (r.right  > R) R = r.right;
                    if (r.bottom > B) B = r.bottom;
                }
                if (R - L < 1 || B - T < 1) return null;
                return { left: L, top: T, right: R, bottom: B };
            }

            const allTargets = textEls.map(
                e => ({ kind: 'text', el: e, key: e.tagName + '.' + (e.className||'').toString().slice(0,40) })
            );
            const boxes = [];
            for (const t of allTargets) {
                const b = glyphBBox(t.el);
                if (b) boxes.push({ ...b, key: t.key, kind: t.kind, el: t.el });
            }
            for (let i = 0; i < boxes.length; i++) {
                for (let j = i + 1; j < boxes.length; j++) {
                    const a = boxes[i], b = boxes[j];
                    // FP structurel v1 : ancêtre/descendant (li contenant ul>li,
                    // blockquote contenant p) — le Range du parent couvre
                    // nécessairement l'enfant. Ce n'est pas un chevauchement.
                    if (a.el === b.el || a.el.contains(b.el) || b.el.contains(a.el)) continue;
                    const overlapX = Math.min(a.right, b.right) - Math.max(a.left, b.left);
                    const overlapY = Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top);
                    if (overlapX > 1 && overlapY > 1) {
                        // FP v2 (#15695) — confirmation par boîtes éléments.
                        // Range.getClientRects() absorbe padding + bordure
                        // des inline à boîte propre (<code>, <sup>, <kbd>,
                        // badge…) : l'union des rects d'un <li> dépasse sa
                        // line-box d'environ 1.2 px et effleure le rect du
                        // voisin alors que l'écran les sépare. Les
                        // getBoundingClientRect() des ÉLÉMENTS ne subissent
                        // pas cette inflation : si les boîtes éléments sont
                        // disjointes, le chevauchement n'existe pas au rendu.
                        const ea = a.el.getBoundingClientRect();
                        const eb = b.el.getBoundingClientRect();
                        const eOverlapX = Math.min(ea.right, eb.right) - Math.max(ea.left, eb.left);
                        const eOverlapY = Math.min(ea.bottom, eb.bottom) - Math.max(ea.top, eb.top);
                        // #16188 — porte de confirmation élément muette = silent suppression.
                        // Comptage explicite des paires éteintes pour observabilité : si la
                        // porte disparaît dans un refactor futur, une mesure bouge. Doctrine
                        // #12719 acceptance 4 ("un marqueur presque-juste qui le DIT ne coûte rien").
                        if (eOverlapX <= 0 || eOverlapY <= 0) {
                            chevauchementsEteints.push({
                                a: a.key, b: b.key,
                                overlap_range: [Math.round(overlapX), Math.round(overlapY)],
                                element_disjoint: true,
                            });
                            continue;
                        }
                        chevauchements.push({
                            a: a.key, b: b.key,
                            a_bbox: [Math.round(a.left), Math.round(a.top), Math.round(a.right), Math.round(a.bottom)],
                            b_bbox: [Math.round(b.left), Math.round(b.top), Math.round(b.right), Math.round(b.bottom)],
                            overlap: [Math.round(overlapX), Math.round(overlapY)],
                            element_overlap: [Math.round(eOverlapX), Math.round(eOverlapY)],
                        });
                    }
                }
            }

            // --- RECOUVREMENT TEXTE × IMAGE (#15351) ---
            // 4 exigences : (a) glyphes par nœud textuel, (b) bbox du
            // contenu rendu de l'image, (c) image peinte au-dessus
            // seulement, (d) opacité effective de la sous-zone peinte.
            // ADVISORY : signalé, jamais bloquant (mesure de FP en cours).
            const recouvrements = [];

            function parseObjPosPart(part, boxSize, paintedSize) {
                const kw = { left: '0%', top: '0%', right: '100%', bottom: '100%', center: '50%' };
                const v = kw[part] !== undefined ? kw[part] : part;
                if (v.endsWith('%')) return (boxSize - paintedSize) * (parseFloat(v) / 100);
                return parseFloat(v) || 0;
            }

            // (b) contenu rendu : object-fit contain/none/scale-down
            // letterboxent — seule la zone peinte repeint les glyphes.
            // fill et cover peignent toute la boîte élément.
            function renderedBox(img) {
                const r = img.getBoundingClientRect();
                const nw = img.naturalWidth, nh = img.naturalHeight;
                if (!nw || !nh || r.width < 4 || r.height < 4) return null;
                const cs = getComputedStyle(img);
                let pw = r.width, ph = r.height;
                const fit = cs.objectFit;
                if (fit === 'none') { pw = nw; ph = nh; }
                else if (fit === 'scale-down') {
                    const s = Math.min(1, r.width / nw, r.height / nh);
                    pw = nw * s; ph = nh * s;
                } else if (fit === 'contain') {
                    const s = Math.min(r.width / nw, r.height / nh);
                    pw = nw * s; ph = nh * s;
                }
                const parts = (cs.objectPosition || '50% 50%').split(/\\s+/);
                const ox = parseObjPosPart(parts[0] || '50%', r.width, pw);
                const oy = parseObjPosPart(parts[1] || '50%', r.height, ph);
                return {
                    left: r.left + ox, top: r.top + oy,
                    right: r.left + ox + pw, bottom: r.top + oy + ph,
                };
            }

            const imgRendues = [];
            root.querySelectorAll('img').forEach(img => {
                const b = renderedBox(img);
                if (b) imgRendues.push({ el: img, src: img.getAttribute('src') || '?', ...b });
            });

            if (imgRendues.length) {
                // (a) glyphes par nœud textuel : un rect par line-box, avec
                // le texte du nœud pour un constat actionnable.
                const walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT);
                const lignesTexte = [];
                let tn;
                while ((tn = walker.nextNode())) {
                    const contenu = (tn.textContent || '').trim();
                    if (!contenu) continue;
                    const rg = document.createRange();
                    rg.selectNodeContents(tn);
                    const rects = rg.getClientRects();
                    for (let k = 0; k < rects.length; k++) {
                        const rr = rects[k];
                        if (rr.width < 1 || rr.height < 1) continue;
                        lignesTexte.push({
                            el: tn.parentElement, text: contenu,
                            left: rr.left, top: rr.top, right: rr.right, bottom: rr.bottom,
                        });
                    }
                }
                for (const tb of lignesTexte) {
                    if (!tb.el) continue;
                    for (const ib of imgRendues) {
                        if (tb.el.contains(ib.el) || ib.el.contains(tb.el)) continue;
                        const ovX = Math.min(tb.right, ib.right) - Math.max(tb.left, ib.left);
                        const ovY = Math.min(tb.bottom, ib.bottom) - Math.max(tb.top, ib.top);
                        if (ovX <= 1 || ovY <= 1) continue;
                        const ix1 = Math.max(tb.left, ib.left), ix2 = Math.min(tb.right, ib.right);
                        const iy1 = Math.max(tb.top, ib.top), iy2 = Math.min(tb.bottom, ib.bottom);
                        // (c) peinte au-dessus ? elementFromPoint sur 5
                        // points de l'intersection. L'image-overlay légitime
                        // (#221 : .overlay-content z-index 2 > .overlay-img
                        // z-index 1) renvoie le texte — pas un défaut.
                        const pts = [
                            [(ix1 + ix2) / 2, (iy1 + iy2) / 2],
                            [ix1 + (ix2 - ix1) * .25, iy1 + (iy2 - iy1) * .25],
                            [ix1 + (ix2 - ix1) * .75, iy1 + (iy2 - iy1) * .25],
                            [ix1 + (ix2 - ix1) * .25, iy1 + (iy2 - iy1) * .75],
                            [ix1 + (ix2 - ix1) * .75, iy1 + (iy2 - iy1) * .75],
                        ];
                        let imgHits = 0, textHits = 0;
                        for (const [px, py] of pts) {
                            const eop = document.elementFromPoint(px, py);
                            if (!eop) continue;
                            if (ib.el === eop || ib.el.contains(eop)) imgHits++;
                            else if (tb.el === eop || tb.el.contains(eop) || eop.contains(tb.el)) textHits++;
                        }
                        let peinteDessus;
                        if (imgHits > 0 && imgHits >= textHits) peinteDessus = true;
                        else if (textHits > 0) peinteDessus = false;
                        else {
                            // 3e élément au-dessus des deux partout : ordre
                            // DOM (l'image APRÈS le texte est peinte après)
                            // départagé par z-index.
                            const rel = ib.el.compareDocumentPosition(tb.el);
                            const zOf = (e) => {
                                const z = getComputedStyle(e).zIndex;
                                return z === 'auto' ? 0 : (parseFloat(z) || 0);
                            };
                            peinteDessus = zOf(ib.el) > zOf(tb.el) ||
                                (zOf(ib.el) === zOf(tb.el) &&
                                 !!(rel & Node.DOCUMENT_POSITION_PRECEDING));
                        }
                        if (!peinteDessus) continue;
                        // (d) opacité effective : JPEG opaque ; PNG
                        // échantillonné sur la sous-zone NATURELLE mappée
                        // depuis la zone rendue intersectée ; erreur canvas
                        // → opaque (fail-closed : on signale, on ne devine
                        // pas une transparence qu'on n'a pas pu lire).
                        let alpha;
                        if (/\\.(jpe?g)(\\?|$)/i.test(ib.src)) {
                            alpha = 1.0;
                        } else {
                            alpha = -1;
                            try {
                                const c = document.createElement('canvas');
                                c.width = 32; c.height = 32;
                                const ctx = c.getContext('2d', { willReadFrequently: true });
                                const rw = ib.right - ib.left, rh = ib.bottom - ib.top;
                                const sx = (ix1 - ib.left) / rw * ib.el.naturalWidth;
                                const sy = (iy1 - ib.top) / rh * ib.el.naturalHeight;
                                const sw = (ix2 - ix1) / rw * ib.el.naturalWidth;
                                const sh = (iy2 - iy1) / rh * ib.el.naturalHeight;
                                if (sw >= 1 && sh >= 1) {
                                    ctx.drawImage(ib.el, sx, sy, sw, sh, 0, 0, 32, 32);
                                    const d = ctx.getImageData(0, 0, 32, 32).data;
                                    let op = 0, tot = 0;
                                    for (let q = 3; q < d.length; q += 4) { tot++; if (d[q] >= 250) op++; }
                                    alpha = op / tot;
                                }
                            } catch (e) { /* canvas taint : alpha reste -1 */ }
                        }
                        if (alpha >= 0 && alpha < 0.05) continue; // zone transparente : n'abîme rien
                        recouvrements.push({
                            texte: tb.text.slice(0, 60),
                            texte_bbox: [Math.round(tb.left), Math.round(tb.top), Math.round(tb.right), Math.round(tb.bottom)],
                            image: ib.src.split('/').pop(),
                            image_bbox_rendu: [Math.round(ib.left), Math.round(ib.top), Math.round(ib.right), Math.round(ib.bottom)],
                            overlap: [Math.round(ovX), Math.round(ovY)],
                            alpha_zone: Math.round(alpha * 1000) / 1000,
                        });
                    }
                }
            }

            // --- OCCUPATION (sur images) ---
            const imgs = Array.from(root.querySelectorAll('img'));
            const imgBoxes = [];
            for (const img of imgs) {
                const r = img.getBoundingClientRect();
                if (r.width < 4 || r.height < 4) continue;
                imgBoxes.push({ left: r.left, top: r.top, right: r.right, bottom: r.bottom });
            }
            // content_bottom sur le CONTENU (glyphes + images), pas sur '*':
            // le footer de pagination touche le bas du canvas sur TOUTES les
            // slides paginées → condition verticale tautologique en v1 (42/93 FP).
            let contentBottom = 0;
            for (const b of [...boxes, ...imgBoxes]) {
                if (b.bottom > contentBottom) contentBottom = b.bottom;
            }
            let occupation = null;
            if (imgBoxes.length >= 1) {
                const xs = imgBoxes.map(b => b.left);
                const rs = imgBoxes.map(b => b.right);
                const minX = Math.min(...xs);
                const maxR = Math.max(...rs);
                const spanX = maxR - minX;
                const center = (minX + maxR) / 2;
                const canvasCenter = canvasW / 2;
                const centers = imgBoxes.map(b => (b.left + b.right) / 2);
                const cMin = Math.min(...centers), cMax = Math.max(...centers);
                const dispersion = imgBoxes.length > 1 ? (cMax - cMin) / canvasW : 0;
                const gapRight = canvasW - maxR;
                const gapLeft = minX;
                occupation = {
                    n_images: imgBoxes.length,
                    img_span: [Math.round(minX), Math.round(maxR)],
                    span_ratio: Math.round(spanX / canvasW * 1000) / 1000,
                    center_offset_pct: Math.round((center - canvasCenter) / canvasW * 1000) / 10,
                    gap_right_pct: Math.round(gapRight / canvasW * 1000) / 10,
                    gap_left_pct: Math.round(gapLeft / canvasW * 1000) / 10,
                    dispersion: Math.round(dispersion * 1000) / 1000,
                    content_bottom: Math.round(contentBottom),
                };
            }

            return { horsCanvas, chevauchements, chevauchementsEteints, recouvrements, occupation, contentBottom: Math.round(contentBottom) };
        }""",
        [canvas_w, canvas_h],
    )

    # #26364 — le VERDICT de la slide est PUR : il se décide dans le module.
    # L'organe mesure (le navigateur), le module décide (le verdict).
    return build_slide_verdict(raw, slide_idx, text_head, canvas_w, canvas_h)


def build_font_pin() -> tuple:
    """Le pin de polices (`--pin-fonts`, #24171), vérifié SANS navigateur.

    Rend `(pin, None)`, ou `(None, motif)` quand le pin est inapplicable
    (polices livrées absentes ou altérées) : `main()` rend alors 3 sans rien
    mesurer — et sans avoir lancé de navigateur, donc sans en dépendre. Le
    module du pin est résolu comme celui du scanner lui-même (module du paquet
    ou script) : un seul objet-module du pin par processus, celui qu'un test
    peut modifier.
    """
    if __package__:
        from .slidev_font_pin import FontPin, FontPinError
    else:
        from slidev_font_pin import FontPin, FontPinError
    try:
        return FontPin(), None
    except FontPinError as exc:
        return None, str(exc)


def launch_browser(pw, font_pin):
    """Lance Chromium ; sous pin, avec les arguments du pin (#24171).

    Même liste que celle entrée dans `font_pin.signature` : sous Linux, Chromium
    hinte sinon les avancées de glyphes et les largeurs s'écartent de Windows de
    −2,1 % à +8,7 % pour une même police livrée. Sans pin, lancement inchangé.
    Fonction séparée : la mesure navigateur couvre le lancement réel, l'ARGUMENT
    est épingle ici, sur toute machine (nœud Windows compris, où il est un
    no-op et ne se voit donc pas manquer).
    """
    return pw.chromium.launch(headless=True,
                              args=font_pin.launch_args if font_pin is not None else None)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--url", type=str, required=True,
                   help="URL du serveur slidev dev déjà démarré (ex. http://localhost:8767/)")
    p.add_argument("--slides-md", type=Path, default=None,
                   help="Chemin slides.md source — canvas du headmatter + mapping file=,line=")
    p.add_argument("--baseline-slide", type=int, default=None,
                   help="Numéro de slide (1-based) qui DOIT être signalée par contrôle positif")
    p.add_argument("--baseline-commit", type=str, default=None,
                   help="SHA du commit baseline (affiché dans le rapport de contrôle positif)")
    p.add_argument("--out", type=Path, default=None, help="Fichier de sortie JSON (défaut : stdout)")
    p.add_argument("--max-slide", type=int, default=0, help="Stop après N slides (0 = toutes)")
    p.add_argument("--wait-ms", type=int, default=400, help="Attente supplémentaire après stabilisation (défaut 400ms)")
    p.add_argument("--github-annotations", action="store_true",
                   help="Émet les constats en ::warning file=,line= (stdout, en plus du JSON sur --out)")
    p.add_argument("--pin-fonts", action="store_true",
                   help="Épingle les polices de rendu (#24171) : les familles système sont "
                        "remplacées par les polices livrées dans scripts/notebook_tools/fonts/, "
                        "de métriques réglées sur la référence Windows — la mesure devient "
                        "reproductible d'une machine à l'autre. Code retour 3 si le pin ne peut "
                        "pas être appliqué (polices absentes ou altérées, feuille non adoptée).")
    args = p.parse_args()

    source_text = None
    if args.slides_md:
        canvas_w, canvas_h = parse_headmatter_canvas(args.slides_md)
        source_text = args.slides_md.read_text(encoding="utf-8", errors="replace")
    else:
        canvas_w, canvas_h = CANVAS_DEFAULT

    slide_lines = slide_start_lines(source_text) if source_text else {}

    results = []
    stale_streaks = []
    prev_head = None
    # #24171 — le pin est VÉRIFIÉ avant tout navigateur : inapplicable, il se
    # dit en exit 3 sans rien mesurer, et sans dépendre d'un Chromium.
    font_pin = None
    if args.pin_fonts:
        font_pin, pin_error = build_font_pin()
        if pin_error is not None:
            print(json.dumps({"error": f"pin de polices inapplicable : {pin_error}",
                              "font_pin": {"enabled": False, "applied": False}}))
            return 3
    # Import lazy : les fonctions pures (split, triage) restent importables
    # sans playwright — les tests unitaires n'en ont pas besoin (la mesure
    # navigateur est couverte par le contrôle positif, cf tests/).
    from playwright.sync_api import sync_playwright

    with sync_playwright() as pw:
        # #24171 — sous pin, le lancement porte les arguments du pin (même
        # liste que celle entrée dans `font_pin.signature`), voir `launch_browser`.
        browser = launch_browser(pw, font_pin)
        ctx = browser.new_context(viewport={"width": canvas_w, "height": canvas_h})
        page = ctx.new_page()
        if font_pin is not None:
            # Le pin se branche AVANT goto : sa feuille est adoptée par le
            # document à sa création, donc avant tout script du deck (Mermaid
            # mesure à l'insertion). Le document lui-même n'est pas intercepté.
            font_pin.attach(page)
        page.goto(args.url, wait_until="networkidle")
        page.wait_for_timeout(2500)  # laisser Slidev initialiser

        total = page.evaluate("() => window.__slidev__?.nav?.total ?? null")
        if not total:
            print(json.dumps({
                "error": f"__slidev__.nav.total absent à {args.url} — le serveur est-il en mode dev ?",
                "hint": "lancer `npx slidev dev --port <X> --open false` au préalable",
            }))
            browser.close()
            return 2

        pin_loaded = None
        if font_pin is not None:
            pin_loaded = font_pin.ensure_loaded(page)
            if not pin_loaded.get("injected") or pin_loaded.get("unloaded"):
                print(json.dumps({
                    "error": "pin de polices non appliqué",
                    "detail": {"feuille adoptée": pin_loaded.get("injected"),
                               "faces non chargées": pin_loaded.get("unloaded"),
                               "erreur d'installation": pin_loaded.get("error")},
                }))
                browser.close()
                return 3

        try:
            cdp = ctx.new_cdp_session(page)
            cdp.send("DOM.enable")
            cdp.send("CSS.enable")
        except Exception:
            cdp = None
        rendered_font_slides = []
        browser_version = browser.version

        if slide_lines and total and len(slide_lines) != total:
            stale_streaks.append(
                f"source/désaccord de comptage : {len(slide_lines)} slides source vs {total} rendues — "
                "le mapping line= peut être décalé"
            )

        i = 1
        while i <= total:
            if args.max_slide and i > args.max_slide:
                break
            page.evaluate(f"() => window.__slidev__.nav.go({i})")
            page.wait_for_timeout(args.wait_ms)
            r = measure_slide(page, i, canvas_w, canvas_h, font_pin=font_pin)
            if r.get("error"):
                stale_streaks.append(f"slide {i}: {r['error']}")
                break
            # name-what-measured : une série de text_head identiques = mesure suspecte
            if prev_head is not None and r["text_head"] == prev_head:
                stale_streaks.append(f"slides {i-1}-{i}: text_head identique {r['text_head'][:40]!r} — mesure possiblement figée")
            prev_head = r["text_head"]
            rendered_font_slides.append({"slide": i, **rendered_fonts(cdp)})
            results.append(r)
            i += 1

        # Sonde d'environnement de polices (#24171) — APRÈS le passage complet,
        # pas au chargement. Advisory : elle n'entre dans aucun compteur et ne
        # modifie pas le code retour.
        #
        # Elle lit le premier élément de texte et le premier `pre, code` de
        # #slide-content, dans l'ordre du document — et #slide-content contient
        # le deck ENTIER (`#slideshow`, un `.slidev-page` par slide, une seule
        # affichée). Mesuré (deck S8, 30 slides, Chromium 156) : aucun `pre` au
        # retour de goto ; quinze montent d'un bloc 2,57 s à 2,60 s plus tard
        # (neuf relevés sur neuf), dans les 70 ms qui suivent la dernière
        # requête d'une rafale de 128 requêtes (six relevés sur six portant les
        # deux signaux). L'attente fixe de 2500 ms laissait donc la sonde à
        # ~100 ms de sa cible ; et cet instant est celui de l'hôte et du
        # serveur de dev : une attente fixe au chargement ne peut pas l'atteindre
        # à coup sûr. Sous pin, la sonde lisait de plus les piles AVANT leur
        # réparation (faites pendant la boucle, sur tout le deck) : le canal
        # monospace mesurait une police SYSTÈME. Ici le surligneur est prêt et
        # les génériques sont réparés.
        if font_pin is not None:
            font_pin.apply(page)
        font_env = probe_font_environment(page)
        browser.close()

    n_total = len(results)
    n_hors = sum(1 for r in results if content_overflow(r))
    n_chev = sum(1 for r in results if r.get("chevauchements"))
    # #16188 — compteur de paires éteintes par la confirmation élément
    # (#15695/#15877) : la porte muette devient un signal mesurable. Si
    # `n_chevauchements_eteints` tombe à 0 sur un deck où l'on sait que
    # des effleurements Range existaient, c'est que la porte a disparu.
    n_eteints = sum(len(r.get("chevauchements_eteints", [])) for r in results)
    n_rec = sum(1 for r in results if r.get("recouvrements"))
    n_occ = sum(1 for r in results if occupation_flagged(r, canvas_h))

    # contrôle positif
    ctrl_positif_ok = None
    ctrl_positif_msg = None
    if args.baseline_slide is not None:
        ctrl = next((r for r in results if r["slide"] == args.baseline_slide), None)
        if ctrl is None:
            ctrl_positif_ok = False
            ctrl_positif_msg = f"baseline slide {args.baseline_slide} absente du deck"
        else:
            signals = content_overflow(ctrl) or bool(ctrl.get("chevauchements"))
            flagged_occ = occupation_flagged(ctrl, canvas_h)
            # la slide 5 @ 6cabc826b : débordement bas 4px (HORS_CANVAS) + images
            # en flux au centre, tiers droit vide (OCCUPATION) — un de ces signaux suffit
            ctrl_positif_ok = signals or flagged_occ
            if not ctrl_positif_ok:
                ctrl_positif_msg = (
                    f"baseline slide {args.baseline_slide} NON signalée — instrument suspect "
                    f"(commit baseline {args.baseline_commit or '?'})"
                )

    report = {
        "canvas": [canvas_w, canvas_h],
        "url": args.url,
        "baseline_slide": args.baseline_slide,
        "baseline_commit": args.baseline_commit,
        "n_slides": n_total,
        "n_hors_canvas": n_hors,
        "n_chevauchements": n_chev,
        "n_chevauchements_eteints": n_eteints,
        "n_recouvrements": n_rec,
        "n_occupation_flagged": n_occ,
        "recouvrement_borne": (
            "ADVISORY — signalé, non compté dans le code retour "
            "(taux de faux positifs à mesurer avant tout câblage bloquant)"
        ),
        "controle_positif_ok": ctrl_positif_ok,
        "controle_positif_msg": ctrl_positif_msg,
        "controle_positif_armed": args.baseline_slide is not None,
        "controle_positif_warning": (
            None if args.baseline_slide is not None
            else "scan sans contrôle positif armé : 'rien à signaler' est "
                 "indistinguable d'un chemin de flagging mort — passer "
                 "--baseline-slide <N> pour distinguer"
        ),
        "stale_warnings": stale_streaks,
        "borne": BORNE,
        "font_dependency": FONT_PIN_DEPENDENCY if font_pin else FONT_DEPENDENCY,
        "font_pin": (
            font_pin.report(pin_loaded, rendered_font_slides) if font_pin
            else {"enabled": False,
                  "hint": "passer --pin-fonts pour une mesure reproductible d'une machine à l'autre (#24171)"}
        ),
        "font_environment": font_env,
        "font_signature": font_signature(font_env),
        "results": results,
        "_slide_lines": {str(k): v for k, v in slide_lines.items()},
    }

    report["rendering_conditions"] = rendering_conditions(
        browser_version, [canvas_w, canvas_h], rendered_font_slides,
        font_pin.signature if font_pin else None)
    out_str = json.dumps(report, ensure_ascii=False, indent=2)
    if args.out:
        args.out.write_text(out_str, encoding="utf-8", newline="")
    print(out_str)

    if args.github_annotations:
        for a in github_annotations(report, args.slides_md or Path("slides.md")):
            print(a)

    if ctrl_positif_ok is False:
        return 2
    if n_hors or n_chev or n_occ:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
