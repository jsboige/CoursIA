"""Tests du manifeste de routabilité des projets QC hors ligue (#31744).

Le manifeste `shadow/offleague_routability.json` applique aux projets du dépôt qui ne
sont pas des poches de la ligue la règle de classe pré-inscrite dans #31400
(`league_routability.route_class`), avec les mêmes faits de source et le même format de
preuve. Ces tests lisent le manifeste committé : chargement fail-closed par
`validate_entry`, population exactement égale à la liste pré-inscrite dans l'issue,
disjonction avec la ligue, sources présentes sur disque, et classes figées pour qu'un
fait modifié qui change une classe se voie à la revue.
"""

from __future__ import annotations

import json
from pathlib import Path

import league_routability as rt

OFFLEAGUE = rt.MANIFEST.with_name("offleague_routability.json")
REPO_ROOT = rt.MANIFEST.resolve().parents[4]
PROJECTS = "MyIA.AI.Notebooks/QuantConnect/projects/"

# Population pré-inscrite dans #31744 (24 dossiers, ordre lexical).
PRE_REGISTERED = (
    "Clustering-Fundamentals-ML", "Congress-Trades-Copy", "Dividend-Harvesting-ML",
    "ETF-Pairs", "Filing-Language-Stability", "HighBookToMarketFScore-QC",
    "IchimokuEnergySector-QC", "LowBeta-Industries-QC", "MAXEffect-VIXLeverage-QC",
    "ML-Chronos-Foundation", "ML-Ensemble", "ML-FeatureEngineering",
    "ML-FinBERT-Sentiment", "ML-Gaussian-Classifier", "ML-Temporal-CNN",
    "OpeningRangeBreakout", "PCA-StatArbitrage", "Positive-Negative-Splits-ML",
    "PuppiesOfTheDow-QC", "SectorMomentum", "ShortUnprofitableIntl-QC",
    "ThreeZone781Correlation", "ThreeZoneSPYDrawdownRotation", "composite-c2-equityfactor",
)

# Classes rendues par la règle de #31400 sur les faits relevés (figées par ce test).
EXPECTED_CLASSES: dict[str, str] = {
    "clustering-fundamentals-ml": "R1",
    "composite-c2-equityfactor": "R2",
    "congress-trades-copy": "R0",
    "dividend-harvesting-ml": "R1",
    "etf-pairs": "R0",
    "filing-language-stability": "R1",
    "highbooktomarketfscore-qc": "R1",
    "ichimokuenergysector-qc": "R0",
    "lowbeta-industries-qc": "R1",
    "maxeffect-vixleverage-qc": "R0",
    "ml-chronos-foundation": "R1",
    "ml-ensemble": "R1",
    "ml-featureengineering": "R1",
    "ml-finbert-sentiment": "R0",
    "ml-gaussian-classifier": "R1",
    "ml-temporal-cnn": "R0",
    "openingrangebreakout": "R0",
    "pca-statarbitrage": "R1",
    "positive-negative-splits-ml": "R0",
    "puppiesofthedow-qc": "R1",
    "sectormomentum": "R3",
    "shortunprofitableintl-qc": "R0",
    "threezone781correlation": "R2",
    "threezonespydrawdownrotation": "R2",
}


def _folder(entry: dict) -> str:
    source = entry["source"]
    assert source.startswith(PROJECTS), source
    return source[len(PROJECTS):].split("/", 1)[0]


def test_offleague_manifest_loads_fail_closed():
    manifest = rt.load_manifest(OFFLEAGUE)
    assert len(manifest) == len(PRE_REGISTERED)


def test_offleague_population_is_the_pre_registered_list():
    manifest = rt.load_manifest(OFFLEAGUE)
    assert sorted(_folder(e) for e in manifest.values()) == sorted(PRE_REGISTERED)


def test_offleague_is_disjoint_from_the_league():
    league = rt.load_manifest()
    offleague = rt.load_manifest(OFFLEAGUE)
    assert not set(league) & set(offleague)
    league_dirs = {Path(e["source"]).parent for e in league.values()}
    assert not league_dirs & {Path(e["source"]).parent for e in offleague.values()}


def test_offleague_sources_exist_and_evidence_stays_in_project():
    for ident, entry in rt.load_manifest(OFFLEAGUE).items():
        assert (REPO_ROOT / entry["source"]).is_file(), ident
        prefix = PROJECTS + _folder(entry) + "/"
        for fact in rt.FACTS:
            for proof in entry[f"{fact}_evidence"]:
                assert proof.startswith(prefix), (ident, proof)
                assert f"@{entry['source_revision']}:" in proof, (ident, proof)


def test_offleague_daily_leveraged_flag_is_boolean_and_trace_is_absent():
    data = json.loads(OFFLEAGUE.read_text(encoding="utf-8"))
    for entry in data["pockets"]:
        assert isinstance(entry["daily_leveraged_product"], bool), entry["id"]
        # Hors ligue : aucune trace de ligue à rapprocher, le champ le dit.
        assert entry["trace_match"] == "NOT_IN_LEAGUE", entry["id"]


def test_offleague_classes_are_frozen():
    manifest = rt.load_manifest(OFFLEAGUE)
    assert {k: rt.route_class(e) for k, e in manifest.items()} == EXPECTED_CLASSES
