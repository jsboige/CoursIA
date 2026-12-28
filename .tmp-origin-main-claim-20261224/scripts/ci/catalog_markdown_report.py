#!/usr/bin/env python3
"""La couche de RENDU de la page de catalogue (#26364, tranche T7).

``scripts/notebook_tools/generate_catalog.py`` rend la page Markdown du
catalogue : il trie les entrees, les regroupe par serie et par
sous-serie, compte les statuts et les maturites, appelle le module pur des
technologies, echappe les caracteres sensibles du Markdown et ecrit le lien
vers le carnet. Ce module ne parle a PERSONNE : il ne lit aucun fichier,
n'ecrit aucun fichier, n'appelle aucun sous-processus et ne consulte ni
l'horloge ni le journal. Il rend la page a partir de donnees recues en
parametre.

Ce qui est decide ici
---------------------
* l'ORDRE de la page : les entrees sont triees par chemin -- la page ne
  depend pas de l'ordre de l'appelant -- les series suivent l'ordre de
  `SERIES_ORDER` puis le reste par ordre alphabetique, les sous-series
  portent le CHEMIN COMPLET (`A/B`, pas `A`) et la racine d'une serie
  vient d'abord ;
* les COMPTEURS publies : statuts, maturites, exigences ;
* le RENDU des cellules : echappement Markdown, encodage du lien,
  troncature du titre et du noyau sur un mot ;
* le LIEN vers le carnet : present quand la cible existe, sinon le nom
  reste visible suivi de la mention `(missing)`.

Ce qui reste dans l'organe
-------------------------
* l'EXISTENCE des cibles : l'organe regarde le disque et passe la liste
  des liens dont la cible existe -- le module decide de la mise en page,
  il ne regarde rien ;
* la section « Technology Summary » : ses lignes sont rendues par
  `catalog_technologies.technology_summary_lines`, deja un module pur et
  deja teste ; l'organe les passe au module, qui decide de leur place
  dans la page ;
* la liste des series (`SERIES_ORDER`) et le nom du dossier des carnets :
  ce sont des faits du depot, ils restent chez l'organe.

Un module propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie, n'ecrit AUCUN fichier et n'imprime AUCUNE ligne.
`generate_catalog.generate_markdown_report` reste le seul a parler au
disque.

L'encodeur d'URL (`urllib.parse.quote`) est un calcul de chaine, pas un
acces reseau : il reste dans le module, et la preuve de purete du test
l'autorise explicitement.
"""
from __future__ import annotations

from urllib.parse import quote

#: Bucket des carnets qui vivent directement a la racine de leur serie.
ROOT_BUCKET = "Racine"

#: Longueur maximale du titre pedagogique affiche dans une cellule.
TITRE_LIMITE = 50

#: Longueur maximale du noyau affiche dans une cellule.
NOYAU_LIMITE = 30


def md_escape_cell(text: str) -> str:
    """Escape Markdown-sensitive characters inside a table cell (#15490).

    Pipes break the cell, backticks switch to code spans, square brackets open
    link syntax -- all three appear in real notebook titles/kernels.
    Backslash is escaped first so it cannot counterfeit the other escapes.
    """
    text = text.replace("\\", "\\\\")
    text = text.replace("|", "\\|")
    text = text.replace("`", "\\`")
    text = text.replace("[", "\\[")
    text = text.replace("]", "\\]")
    return text


def md_href(path: str) -> str:
    """Percent-encode a repo-relative path for use as a Markdown href.

    Spaces, accents and parentheses must not leak into the URL: GitHub would
    break the link at the first space. '/' stays literal (path separators).
    '&' also stays literal: it is a legal URL sub-delim that Markdown handles
    raw, and Quarto's link resolver does NOT decode %26 -- encoding it broke
    the 3 ML.Net `Data&Features` links at render time (measured, #15490).
    """
    return quote(path, safe="/&")


def truncate_at_word(text: str, limit: int) -> str:
    """Truncate on a word boundary with an ellipsis instead of mid-word cuts."""
    if len(text) <= limit:
        return text
    cut = text[: limit + 1]
    boundary = cut.rfind(" ")
    if boundary <= 0:
        return text[:limit] + "…"
    return cut[:boundary].rstrip() + "…"


def order_entries(entries: list[dict]) -> list[dict]:
    """Les entrees triees par chemin : la page ne depend pas de l'appelant.

    Une entree sans chemin se range en premier (chemin vide), comme avant
    l'extraction. Le tri est STABLE : deux entrees de meme chemin gardent
    l'ordre de l'appelant.
    """
    return sorted(entries, key=lambda e: e.get("path", ""))


def serie_buckets(items: list[dict]) -> list[tuple[str, list[dict]]]:
    """Group a serie's entries by full sous-serie path; root notebooks under Racine.

    Le bucket est le CHEMIN COMPLET de sous-serie (#24994) : un carnet
    ``Serie/A/B/nb.ipynb`` vit sous ``A/B``, pas sous ``A`` -- chaque niveau de
    l'arbre reste visible jusqu'au carnet, et les buckets restent disjoints
    (leur somme reconcilie le total de la serie, cf l'assertion des tests).
    Markdown plafonne les headings a h6 alors que l'arbre reel descend a 5
    niveaux de sous-serie (mesure #24994) : une heading par bucket portant le
    chemin complet tient a toute profondeur, la ou des headings imbriques par
    niveau casseraient. Les entrees synthetiques qui ne portent que
    ``sous_serie`` (tests, consommateurs tiers) retombent sur ce champ.

    Deterministic order: Racine first, then paths alphabetically
    (case-insensitive, exact case as tiebreaker).
    """
    buckets: dict[str, list[dict]] = {}
    for e in items:
        name = e.get("sous_serie_path") or e.get("sous_serie") or ROOT_BUCKET
        buckets.setdefault(name, []).append(e)
    return sorted(
        buckets.items(),
        key=lambda kv: (kv[0] != ROOT_BUCKET, kv[0].lower(), kv[0]),
    )


def serie_order(
    by_serie: dict[str, list[dict]],
    series_order: list[str],
) -> list[str]:
    """SERIES_ORDER first (only series present), then the rest, sorted.

    A serie absent from SERIES_ORDER used to be silently dropped from the
    report; it must still render (#15490).
    """
    listed = [s for s in series_order if s in by_serie]
    rest = sorted(s for s in by_serie if s not in series_order)
    return listed + rest


def notebook_basename(path: str) -> str:
    """Le nom du fichier d'un chemin, comme le fait `Path(...).name`.

    Les chemins du catalogue sont en barres obliques (l'organe ecrit
    `str(rel).replace("\\", "/")`), et le composant `.` n'y figure pas :
    le nom est donc le dernier composant non vide. La regle est celle de
    `pathlib` -- un composant `.` ne compte pas -- sans dependre de
    `pathlib` : le module ne touche pas au disque.
    """
    composants = [p for p in path.split("/") if p and p != "."]
    return composants[-1] if composants else ""


def notebook_rel_link(path: str, notebooks_dir_name: str) -> str:
    """Le lien du carnet, relatif a la racine du depot.

    Les chemins d'entree sont relatifs a `MyIA.AI.Notebooks/`, mais l'artefact
    Markdown vit a la racine du depot : le lien porte donc le prefixe du
    dossier des carnets. Un carnet sans chemin n'a pas de lien.
    """
    return f"{notebooks_dir_name}/{path}" if path else ""


def render_markdown_report(
    entries: list[dict],
    *,
    technology_lines: list[str],
    existing_links: set[str],
    series_order: list[str],
    notebooks_dir_name: str,
) -> str:
    """La page Markdown du catalogue, rendue a partir des entrees.

    `entries` : les entrees du catalogue.
    `technology_lines` : les lignes de la section « Technology Summary »,
    rendues par `catalog_technologies` -- l'organe les fournit, le module
    decide de leur place dans la page.
    `existing_links` : les liens dont la cible existe sur le disque ; une
    cible absente se rend en nom visible suivi de `(missing)`.
    `series_order` : l'ordre de publication des series.
    `notebooks_dir_name` : le nom du dossier des carnets, prefixe des liens.

    Deterministic: no wall-clock timestamp -- two generations at the same SHA
    are byte-identical. Entries are re-sorted by path so the report does not
    depend on the caller's ordering.

    Structure:
      - Status/Maturity summaries rendered from the DATA (any status or
        maturity value present appears -- no closed list that would hide
        NO_CODE or a future value);
      - an aggregate table serie x sous-serie whose rows sum to the grand
        total (reconciliation is asserted by tests);
      - per-serie sections (SERIES_ORDER first, unknown series after),
        each split into sous-serie buckets (root notebooks under Racine);
      - one row per notebook: full canonical basename (clickable link to the
        real path when the target exists, plain text + `(missing)` marker
        otherwise) DISTINCT from the pedagogical title.
    """
    ordered = order_entries(entries)

    by_serie: dict[str, list[dict]] = {}
    status_counts: dict[str, int] = {}
    maturity_counts: dict[str, int] = {}
    for e in ordered:
        by_serie.setdefault(e["serie"], []).append(e)
        status_counts[e["status"]] = status_counts.get(e["status"], 0) + 1
        m = e.get("maturity", "UNKNOWN")
        maturity_counts[m] = maturity_counts.get(m, 0) + 1

    lines = [
        # Quarto takes the browser-tab title from frontmatter pagetitle;
        # without it the rendered page is titled by its file slug
        # ("course_catalog.generated", measured 03/11 on #10921 criterion 5).
        # The README pages get theirs from hand-written frontmatter (#24259);
        # this file is generated, so the generator owns its title.
        "---",
        "pagetitle: \"CoursIA Notebook Catalog\"",
        "---",
        "",
        # Page-scoped responsive guard: the 8-column notebook tables are wider
        # than a ~400px viewport; without this rule the PAGE itself scrolls
        # horizontally on mobile (measured: 904px scrollWidth at 400px). The
        # style only ships in this generated page, so the rest of the Quarto
        # site is untouched. GitHub MD rendering sanitizes <style> -- harmless.
        "<style>",
        "/* Wide catalog tables scroll inside the page -- never widen the page (#15490). */",
        "#quarto-document-content table { display: block; overflow-x: auto; }",
        "</style>",
        "",
        "# CoursIA Notebook Catalog",
        "",
        f"Total notebooks: {len(ordered)}",
        "",
        "## Status Summary",
        "",
    ]
    for status in sorted(status_counts):
        lines.append(f"- **{status}**: {status_counts[status]}")
    lines.append(f"- **TOTAL**: {len(ordered)}")

    # Par technologie, pas par alias de noyau (#29416) ; le noyau brut reste lisible.
    lines.extend(technology_lines)

    lines.extend(["", "## Maturity Summary", ""])
    for maturity in sorted(maturity_counts):
        lines.append(f"- **{maturity}**: {maturity_counts[maturity]}")
    lines.append(f"- **TOTAL**: {len(ordered)}")

    series = serie_order(by_serie, series_order)

    # Aggregate serie/sous-serie table: every row is a disjoint bucket, so the
    # column sums to the grand total exactly (asserted in tests).
    lines.extend(["", "## Series / Sub-series Totals", ""])
    lines.append("| Series | Sub-series | Notebooks |")
    lines.append("|--------|-----------|-----------|")
    for serie in series:
        for bucket_name, bucket_items in serie_buckets(by_serie[serie]):
            lines.append(
                f"| {md_escape_cell(serie)} | {md_escape_cell(bucket_name)} "
                f"| {len(bucket_items)} |"
            )
    lines.append(f"| **TOTAL** | | **{len(ordered)}** |")

    lines.extend(["", "## By Series", ""])
    for serie in series:
        items = by_serie[serie]
        statuses: dict[str, int] = {}
        maturities: dict[str, int] = {}
        for e in items:
            statuses[e["status"]] = statuses.get(e["status"], 0) + 1
            m = e.get("maturity", "UNKNOWN")
            maturities[m] = maturities.get(m, 0) + 1
        status_str = ", ".join(
            f"{md_escape_cell(s)}:{c}" for s, c in sorted(statuses.items())
        )
        mat_str = ", ".join(
            f"{md_escape_cell(m)}:{c}" for m, c in sorted(maturities.items())
        )
        lines.append(f"### {serie} ({len(items)} notebooks) — {status_str} | {mat_str}")
        lines.append("")
        for bucket_name, bucket_items in serie_buckets(items):
            lines.append(f"#### {bucket_name} ({len(bucket_items)})")
            lines.append("")
            lines.append(
                "| # | Notebook | Title | Kernel | Status | Maturity | Difficulté | Recherche | Duration | Owner |"
            )
            lines.append(
                "|---|----------|-------|--------|--------|----------|------------|----------|----------|-------|"
            )
            for i, e in enumerate(bucket_items, 1):
                basename = notebook_basename(e["path"]) if e.get("path") else ""
                # Entry paths are relative to MyIA.AI.Notebooks/, but the MD
                # artifact lives at repo root: the href AND the existence
                # check both need the MyIA.AI.Notebooks/ prefix.
                rel_link = (
                    notebook_rel_link(e["path"], notebooks_dir_name)
                    if e.get("path") else ""
                )
                if rel_link and rel_link in existing_links:
                    notebook_cell = (
                        f"[{md_escape_cell(basename)}]({md_href(rel_link)})"
                    )
                else:
                    # Missing target: a link would 404 the rendered page --
                    # keep the basename visible and SIGNAL the absence.
                    notebook_cell = f"{md_escape_cell(basename)} *(missing)*"
                title = md_escape_cell(truncate_at_word(e["title"], TITRE_LIMITE))
                kernel = md_escape_cell(truncate_at_word(e["kernel"], NOYAU_LIMITE))
                status_cell = md_escape_cell(str(e.get("status", "")))
                maturity_cell = md_escape_cell(
                    str(e.get("maturity", "UNKNOWN"))
                )
                duration_cell = md_escape_cell(
                    str(e.get("duree_estimee", ""))
                )
                owner_cell = md_escape_cell(
                    str(e.get("owner_logique", ""))
                )
                lines.append(
                    f"| {i} | {notebook_cell} | {title} | {kernel} "
                    f"| {status_cell} | {maturity_cell} | "
                    f"{md_escape_cell(str(e.get('difficulte') or '—'))} | "
                    f"{md_escape_cell(str(e.get('recherche') or '—'))} | "
                    f"{duration_cell} | {owner_cell} |"
                )
            lines.append("")

    # Requirements summary
    req_counts = {
        "API": sum(1 for e in entries if e["requires_api"]),
        "GPU": sum(1 for e in entries if e["requires_gpu"]),
        "Cloud": sum(1 for e in entries if e["requires_cloud"]),
        "WSL": sum(1 for e in entries if e["requires_wsl"]),
        "Local": sum(1 for e in entries if e["executable_locally"]),
    }
    lines.extend(["", "## Requirements", ""])
    for req, count in req_counts.items():
        lines.append(f"- **{req}**: {count} notebooks")

    return "\n".join(lines)
