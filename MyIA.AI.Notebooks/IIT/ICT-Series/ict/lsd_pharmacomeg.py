"""Chaîne de mesure de l'analyse LSD scellée, et son étalonnage sans données LSD.

Le protocole, ses réglages et ses verdicts sont fixés par
``docs/ict/lsd-pharmacomeg-pre-enregistrement.md`` (§4), commité avant toute
statistique. Ce module en traduit la partie mesure : filtres, époques, spectre,
paramétrisation, HFD, LZC, et le pont HFD <-> exposant apériodique calibré sur du
bruit synthétique. Il ne contient aucun contraste LSD/placebo.

``python -m ict.lsd_pharmacomeg`` recalcule le pont et réécrit
``ict/results/lsd_pharmacomeg_calibration.json`` (quelques minutes de CPU).
Dépendances : l'extra ``meg`` de ``pyproject.toml``.
"""
from __future__ import annotations

from dataclasses import dataclass
from importlib.metadata import version
import json
from pathlib import Path

import numpy as np
from numba import njit
from scipy.interpolate import PchipInterpolator
from scipy.optimize import linear_sum_assignment
from scipy.signal import welch

BAND_PASS = (1.0, 120.0)
NOTCHES = (50.0, 100.0)
NOTCH_REPAIR_WIDTH = 3.0
EPOCH_SECONDS = 2.0
KMAX = 18
FIT_RANGE = (1.0, 120.0)
PEAK_SETTINGS = dict(peak_width_limits=(1.0, 12.0), max_n_peaks=5,
                     min_peak_height=0.0, peak_threshold=2.0)
CALIPER = 0.2
BANDS = {"alpha": (6.0, 15.0), "beta": (15.0, 35.0)}


def filter_signal(values: np.ndarray, sample_rate: float) -> np.ndarray:
    """Passe-bande 1-120 Hz puis coupe-bande à 50 et 100 Hz, phase nulle, réglages mne."""
    import mne

    data = np.atleast_2d(np.asarray(values, dtype=np.float64))
    data = mne.filter.filter_data(data, sample_rate, *BAND_PASS, verbose="ERROR")
    return mne.filter.notch_filter(data, sample_rate, np.array(NOTCHES), verbose="ERROR")


def split_epochs(values: np.ndarray, sample_rate: float) -> np.ndarray:
    """Époques de 2 s sans recouvrement : tableau (époques, capteurs, échantillons)."""
    size = int(round(EPOCH_SECONDS * sample_rate))
    count = values.shape[1] // size
    if count == 0:
        raise ValueError("Signal plus court qu'une époque")
    return values[:, :count * size].reshape(values.shape[0], count, size).swapaxes(0, 1)


def higuchi_by_epoch(epochs: np.ndarray) -> np.ndarray:
    """HFD (Kmax = 18) de chaque époque et de chaque capteur."""
    import antropy

    flat = np.ascontiguousarray(epochs, dtype=np.float64).reshape(-1, epochs.shape[-1])
    return np.array([antropy.higuchi_fd(x, kmax=KMAX) for x in flat]).reshape(epochs.shape[:2])


def _slope_dimension(log_length: np.ndarray) -> np.ndarray:
    """2 - H, où H est la pente de ``log_length`` contre ln k, k = 1..Kmax."""
    x = np.log(np.arange(1, KMAX + 1))
    x -= x.mean()
    return 2 - (log_length @ x) / (x @ x)


def increment_dimensions(epochs: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """HFD lue sur les accroissements absolus moyens, puis sur leur racine quadratique.

    La première est la HFD, aux bords d'époque près. La seconde ne dépend que du
    spectre de l'époque. Leur écart est nul pour un signal gaussien : il isole ce
    que la complexité doit à autre chose qu'au spectre.
    """
    absolute, quadratic = [], []
    for k in range(1, KMAX + 1):
        step = epochs[..., k:] - epochs[..., :-k]
        absolute.append(np.log(np.abs(step).mean(axis=-1)))
        quadratic.append(0.5 * np.log((step ** 2).mean(axis=-1)))
    return (_slope_dimension(np.stack(absolute, axis=-1)),
            _slope_dimension(np.stack(quadratic, axis=-1)))


def spectral_dimension(freqs: np.ndarray, power: np.ndarray, sample_rate: float) -> np.ndarray:
    """HFD d'un signal gaussien stationnaire de ce spectre (Wiener-Khintchine)."""
    lags = np.arange(1, KMAX + 1)[:, None] / sample_rate
    gap = (1 - np.cos(2 * np.pi * lags * freqs)) @ np.asarray(power)[..., None]
    return _slope_dimension(0.5 * np.log(gap[..., 0]))


@njit(cache=False)
def _lz76_phrases(bits: np.ndarray) -> int:
    """Nombre de phrases LZ76 d'une suite binaire, par automate des suffixes.

    À chaque position, l'automate reconnaît les facteurs du passé strict. La
    phrase courante s'allonge tant qu'elle a déjà été vue, recouvrement permis,
    ce qui est la règle de ``antropy``, en temps linéaire et non quadratique.
    """
    n = bits.size
    follow = np.full((2 * n, 2), -1, dtype=np.int32)
    link = np.full(2 * n, -1, dtype=np.int32)
    length = np.zeros(2 * n, dtype=np.int32)
    size, last, state, matched, phrases = 1, 0, 0, 0, 0
    for i in range(n):
        c = bits[i]
        if follow[state, c] != -1:
            state = follow[state, c]
            matched += 1
        else:
            phrases += 1
            state = matched = 0
        new = size
        size += 1
        length[new] = length[last] + 1
        p = last
        while p != -1 and follow[p, c] == -1:
            follow[p, c] = new
            p = link[p]
        if p == -1:
            link[new] = 0
        else:
            q = follow[p, c]
            if length[p] + 1 == length[q]:
                link[new] = q
            else:
                clone = size
                size += 1
                length[clone] = length[p] + 1
                follow[clone] = follow[q]
                link[clone] = link[q]
                while p != -1 and follow[p, c] == q:
                    follow[p, c] = clone
                    p = link[p]
                link[q] = link[new] = clone
        last = new
        # Un état dédoublé ne garde que ses facteurs longs : suivre le nôtre.
        while state != 0 and matched <= length[link[state]]:
            state = link[state]
    return phrases + (matched > 0)


def lempel_ziv(values: np.ndarray) -> float:
    """LZC normalisée, binarisée à la moyenne ; égale à celle d'``antropy``."""
    x = np.asarray(values, dtype=np.float64)
    if x.ndim != 1 or x.size < 2:
        raise ValueError("Une série d'au moins deux points est attendue")
    bits = (x > x.mean()).astype(np.uint8)
    return float(_lz76_phrases(bits) / (x.size / np.log2(x.size)))


def epoch_spectra(epochs: np.ndarray, sample_rate: float) -> tuple[np.ndarray, np.ndarray]:
    """Spectre de chaque époque : Hann de 2 s, donc résolution de 0,5 Hz."""
    return welch(epochs, fs=sample_rate, window="hann", nperseg=epochs.shape[-1], axis=-1)


def repair_line_noise(freqs: np.ndarray, power: np.ndarray) -> np.ndarray:
    """Remplace 3 Hz autour de 50 et 100 Hz par une droite en log-puissance."""
    repaired = np.log10(power)
    for line in NOTCHES:
        half = NOTCH_REPAIR_WIDTH / 2
        inside = np.flatnonzero((freqs > line - half) & (freqs < line + half))
        edges = [inside[0] - 1, inside[-1] + 1]
        repaired[..., inside] = np.apply_along_axis(
            lambda y: np.interp(freqs[inside], freqs[edges], y[edges]), -1, repaired)
    return 10 ** repaired


@dataclass(frozen=True)
class SpectralFit:
    """Paramètres apériodiques et pics d'un spectre ; un pic absent vaut NaN."""

    exponent: float
    offset: float
    r_squared: float
    peak_frequency: dict[str, float]
    peak_power: dict[str, float]
    peaks: np.ndarray | None = None


def fit_spectrum(freqs: np.ndarray, power: np.ndarray, *,
                 fit_range: tuple[float, float] = FIT_RANGE,
                 mode: str = "fixed") -> SpectralFit:
    """Paramétrise un spectre moyen, bruit de secteur déjà réparé."""
    from fooof import FOOOF
    from fooof.sim.gen import gen_aperiodic

    model = FOOOF(aperiodic_mode=mode, verbose=False, **PEAK_SETTINGS)
    model.fit(freqs, power, list(fit_range))
    aperiodic = model.get_params("aperiodic_params")
    peaks = np.atleast_2d(model.get_params("gaussian_params"))
    flat = model.power_spectrum - gen_aperiodic(model.freqs, aperiodic, mode)
    centre, height = {}, {}
    for name, (low, high) in BANDS.items():
        found = peaks[(peaks[:, 0] >= low) & (peaks[:, 0] < high)]
        centre[name] = float(found[np.argmax(found[:, 1]), 0]) if len(found) else float("nan")
        height[name] = float(flat[(model.freqs >= low) & (model.freqs < high)].max())
    return SpectralFit(float(aperiodic[-1]), float(aperiodic[0]),
                       float(model.get_params("r_squared")), centre, height, peaks)


def power_law_noise(exponent: float, samples: int, sample_rate: float,
                    rng: np.random.Generator) -> np.ndarray:
    """Bruit gaussien stationnaire de densité spectrale ``1/f^exponent``, sans moyenne."""
    freqs = np.fft.rfftfreq(samples, 1.0 / sample_rate)
    spectrum = rng.standard_normal(freqs.size) + 1j * rng.standard_normal(freqs.size)
    spectrum[0] = 0.0
    spectrum[1:] *= freqs[1:] ** (-exponent / 2)
    return np.fft.irfft(spectrum, samples)


@dataclass(frozen=True)
class HiguchiBridge:
    """Pont g(exposant) = HFD attendue d'un fond en loi de puissance pur.

    Hors de la grille étalonnée, le pont rend NaN : il n'extrapole pas.
    """

    exponents: np.ndarray
    values: np.ndarray

    def __post_init__(self) -> None:
        if np.any(np.diff(self.exponents) <= 0) or np.any(np.diff(self.values) >= 0):
            raise ValueError("Le pont doit décroître strictement avec l'exposant")

    def __call__(self, exponent: np.ndarray | float) -> np.ndarray:
        return PchipInterpolator(self.exponents, self.values, extrapolate=False)(exponent)

    @classmethod
    def from_json(cls, path: str | Path) -> HiguchiBridge:
        table = json.loads(Path(path).read_text(encoding="utf-8"))["pont"]
        return cls(np.array(table["exposant"]), np.array(table["hfd_mediane"]))


@dataclass(frozen=True)
class SessionMeasures:
    """Mesures d'une session sur un groupe de capteurs ; un indice par époque."""

    hfd: np.ndarray
    alpha_power: np.ndarray
    offset: np.ndarray
    spectrum: SpectralFit
    beyond_spectrum: np.ndarray | None = None
    freqs: np.ndarray | None = None
    power: np.ndarray | None = None

    def split_spectrum(self) -> tuple[np.ndarray, np.ndarray]:
        """Fond et pics du spectre de session, en log10, sur toute la grille.

        Les pics sont les gaussiennes ajustées entre 6 et 35 Hz ; le fond est
        tout le reste, plancher de bruit et coupe-bande compris.
        """
        peaks = np.zeros(self.freqs.size)
        for centre, height, width in self.spectrum.peaks:
            if BANDS["alpha"][0] <= centre < BANDS["beta"][1]:
                peaks += height * np.exp(-(self.freqs - centre) ** 2 / (2 * width ** 2))
        return np.log10(np.maximum(self.power, 1e-300)) - peaks, peaks


def measure_session(epochs: np.ndarray, sample_rate: float) -> SessionMeasures:
    """HFD moyenne du groupe et ajustements : un par époque, un pour la session."""
    freqs, power = epoch_spectra(epochs, sample_rate)
    group = repair_line_noise(freqs, power.mean(axis=1))
    fits = [fit_spectrum(freqs, row) for row in group]
    session = power.mean(axis=(0, 1))
    absolute, quadratic = increment_dimensions(epochs)
    return SessionMeasures(higuchi_by_epoch(epochs).mean(axis=1),
                           np.array([f.peak_power["alpha"] for f in fits]),
                           np.array([f.offset for f in fits]),
                           fit_spectrum(freqs, repair_line_noise(freqs, session)),
                           (absolute - quadratic).mean(axis=1), freqs, session)


def sign_flip_p(differences: np.ndarray) -> float:
    """P unilatérale exacte d'une hausse, sur les 2^n inversions de signe.

    La statistique est la somme, qui ordonne les configurations comme le t.
    """
    d = np.asarray(differences, dtype=np.float64)
    if d.ndim != 1 or not 1 <= d.size <= 20 or not np.all(np.isfinite(d)):
        raise ValueError("De 1 à 20 différences finies sont attendues")
    sums = np.zeros(1)
    for value in np.abs(d):
        sums = np.concatenate([sums + value, sums - value])
    return float(np.mean(sums >= d.sum() - 1e-12 * np.abs(d).sum()))


def _drug_effect(drug: SessionMeasures, placebo: SessionMeasures) -> tuple[float, float, float]:
    """Effet drogue sur HFD sans puis avec covariables, et VIF de ``drogue``."""
    hfd = np.concatenate([drug.hfd, placebo.hfd])
    arm = np.repeat([1.0, 0.0], [drug.hfd.size, placebo.hfd.size])
    covariates = np.column_stack([np.ones(arm.size),
                                  np.concatenate([drug.alpha_power, placebo.alpha_power]),
                                  np.concatenate([drug.offset, placebo.offset])])
    adjusted = np.linalg.lstsq(np.column_stack([arm, covariates]), hfd, rcond=None)[0][0]
    residual = arm - covariates @ np.linalg.lstsq(covariates, arm, rcond=None)[0]
    vif = np.sum((arm - arm.mean()) ** 2) / np.sum(residual ** 2)
    return float(drug.hfd.mean() - placebo.hfd.mean()), float(adjusted), float(vif)


def _matched_effect(drug: SessionMeasures, placebo: SessionMeasures) -> tuple[float, int]:
    """Différence de HFD entre époques appariées, caliper 0,2 écart-type."""
    a = np.column_stack([drug.alpha_power, drug.offset])
    b = np.column_stack([placebo.alpha_power, placebo.offset])
    gap = np.abs(a[:, None] - b[None]) / np.vstack([a, b]).std(axis=0, ddof=1)
    allowed = np.all(gap <= CALIPER, axis=2)
    rows, columns = linear_sum_assignment(np.where(allowed, gap.sum(axis=2), 1e6))
    kept = allowed[rows, columns]
    if not kept.any():
        return float("nan"), 0
    return float(np.mean(drug.hfd[rows[kept]] - placebo.hfd[columns[kept]])), int(kept.sum())


def power_route(pairs: list[tuple[SessionMeasures, SessionMeasures]]) -> dict:
    """P1 du scellé : que reste-t-il de la hausse à puissance et offset contrôlés ?

    Chaque paire est (drogue, placebo). Le bras de régression décide, sauf si le
    VIF dépasse 10 chez plus de 5 sujets : l'appariement tranche alors.
    """
    raw, adjusted, vif = np.array([_drug_effect(*pair) for pair in pairs]).T
    matched, counts = map(np.array, zip(*[_matched_effect(*pair) for pair in pairs]))
    arm, kept = "regression", adjusted
    verdict = None
    if np.sum(vif > 10) > 5:
        arm, kept = "appariement", matched
        enough = counts >= 30
        if enough.sum() < 0.8 * len(pairs):
            verdict = "NON CONCLUSIF"
        kept, raw = kept[enough], raw[enough]
    if verdict is None and np.median(raw) <= 0:
        verdict = "NON CONCLUSIF"
    share = float(np.median(kept) / np.median(raw)) if len(kept) else float("nan")
    p = sign_flip_p(kept) if len(kept) else float("nan")
    if verdict is None:
        verdict = ("SURVIT" if share >= 0.5 and p < 0.05 else
                   "DISPARAÎT" if share <= 0.25 else "INDÉTERMINÉ")
    return {"verdict": verdict, "bras": arm, "S": share, "p": p,
            "vif_median": float(np.median(vif)), "paires_medianes": float(np.median(counts))}


def aperiodic_route(pairs: list[tuple[SessionMeasures, SessionMeasures]],
                    bridge: HiguchiBridge) -> dict:
    """P2 du scellé : la hausse vaut-elle ce que l'aplatissement mesuré prédit ?"""
    exponent = np.array([[s.spectrum.exponent for s in pair] for pair in pairs])
    observed = np.array([drug.hfd.mean() - placebo.hfd.mean() for drug, placebo in pairs])
    level = np.array([placebo.hfd.mean() for _, placebo in pairs]) - bridge(exponent[:, 1])
    predicted = bridge(exponent[:, 0]) - bridge(exponent[:, 1])
    flattening = exponent[:, 1] - exponent[:, 0]
    ratio = float(np.median(observed) / np.median(predicted))
    if not (np.median(flattening) > 0 and sign_flip_p(flattening) < 0.05
            and np.median(predicted) > 0):
        verdict = "NON CONCLUSIF"
    elif not abs(np.median(level)) <= 0.20:
        verdict = "NON CONCLUSIF_PONT"
    else:
        verdict = "COHÉRENT" if 0.67 <= ratio <= 1.5 else "EXCÈS" if ratio > 1.5 else "DÉFICIT"
    return {"verdict": verdict, "R": ratio, "hausse_observee": float(np.median(observed)),
            "hausse_predite": float(np.median(predicted)),
            "aplatissement": float(np.median(flattening)), "ecart_de_niveau": float(np.median(level))}


def decompose_rise(drug: SessionMeasures, placebo: SessionMeasures) -> dict[str, float]:
    """Hausse de HFD d'un sujet, partagée entre pics, fond et part non spectrale.

    Les parts spectrales échangent le fond ou les pics d'une session contre ceux
    de l'autre, moyennées sur les deux ordres d'échange. ``fermeture`` est ce que
    les trois parts laissent de côté.
    """
    rate = 2 * placebo.freqs[-1]
    (ground_d, peaks_d), (ground_p, peaks_p) = drug.split_spectrum(), placebo.split_spectrum()

    def dimension(ground: np.ndarray, peaks: np.ndarray) -> float:
        return float(spectral_dimension(placebo.freqs, 10 ** (ground + peaks), rate))

    both, none = dimension(ground_d, peaks_d), dimension(ground_p, peaks_p)
    only_ground, only_peaks = dimension(ground_d, peaks_p), dimension(ground_p, peaks_d)
    parts = {"pics": (only_peaks - none + both - only_ground) / 2,
             "fond": (only_ground - none + both - only_peaks) / 2,
             "non spectrale": float(drug.beyond_spectrum.mean() - placebo.beyond_spectrum.mean())}
    total = float(drug.hfd.mean() - placebo.hfd.mean())
    return {"hausse": total, **parts, "fermeture": total - sum(parts.values())}


PARTS = ("pics", "fond", "non spectrale")


def share_route(pairs: list[tuple[SessionMeasures, SessionMeasures]]) -> dict:
    """P7 : laquelle des trois parts porte la hausse de HFD ?

    Une part est porteuse si elle vaut au moins la moitié de la hausse médiane et
    si elle est positive à p < 0,05. ``MIXTE`` : aucune, ou plusieurs.
    """
    rows = [decompose_rise(*pair) for pair in pairs]
    column = {name: np.array([row[name] for row in rows]) for name in rows[0]}
    rise = float(np.median(column["hausse"]))
    shares = {name: float(np.median(column[name]) / rise) for name in (*PARTS, "fermeture")}
    p = {name: sign_flip_p(column[name]) for name in PARTS}
    carriers = [name for name in PARTS if shares[name] >= 0.5 and p[name] < 0.05]
    if rise <= 0 or sign_flip_p(column["hausse"]) >= 0.05 or abs(shares["fermeture"]) > 0.25:
        verdict = "NON CONCLUSIF"
    else:
        verdict = carriers[0].upper() if len(carriers) == 1 else "MIXTE"
    return {"verdict": verdict, "hausse": rise, "parts": shares, "p": p}


BRIDGE_EXPONENTS = np.round(np.arange(0.5, 3.0 + 1e-9, 0.05), 2)
BRIDGE_REALISATIONS = 20
BRIDGE_SECONDS = 420
BRIDGE_RATE = 1200.0
BRIDGE_SEED = 20463
RESULTS = Path(__file__).with_name("results") / "lsd_pharmacomeg_calibration.json"


def bridge_point(exponent: float, realisations: int = BRIDGE_REALISATIONS,
                 seconds: float = BRIDGE_SECONDS, sample_rate: float = BRIDGE_RATE,
                 seed: int = BRIDGE_SEED) -> dict[str, np.ndarray]:
    """Mesures de la chaîne complète sur des bruits de même exposant.

    Chaque exposant a son propre générateur, si bien qu'un point du pont se
    recalcule seul et redonne les valeurs publiées.
    """
    rng = np.random.default_rng([seed, int(round(100 * exponent))])
    samples = int(round(seconds * sample_rate))
    noise = np.stack([power_law_noise(exponent, samples, sample_rate, rng)
                      for _ in range(realisations)])
    epochs = split_epochs(filter_signal(noise, sample_rate), sample_rate)
    freqs, power = epoch_spectra(epochs, sample_rate)
    fits = [fit_spectrum(freqs, row) for row in repair_line_noise(freqs, power.mean(axis=0))]
    return {
        "hfd": higuchi_by_epoch(epochs).mean(axis=0),
        "lzc": np.array([lempel_ziv(epochs[:, k].ravel()) for k in range(realisations)]),
        "exposant_estime": np.array([f.exponent for f in fits]),
        "r2": np.array([f.r_squared for f in fits]),
        **{f"pic_{band}": np.array([f.peak_frequency[band] for f in fits]) for band in BANDS},
        **{f"puissance_{band}": np.array([f.peak_power[band] for f in fits]) for band in BANDS},
    }


def calibrate_bridge() -> dict:
    """Pont scellé : médiane de HFD par exposant, avec ses diagnostics."""
    points = [bridge_point(float(x)) for x in BRIDGE_EXPONENTS]

    def column(function, name: str) -> list[float]:
        return [round(float(function(p[name])), 6) for p in points]

    return {
        "protocole": "docs/ict/lsd-pharmacomeg-pre-enregistrement.md, §4, Calibration",
        "reglages": {"frequence_hz": BRIDGE_RATE, "duree_s": BRIDGE_SECONDS,
                     "realisations": BRIDGE_REALISATIONS, "graine": BRIDGE_SEED, "kmax": KMAX,
                     "passe_bande_hz": BAND_PASS, "coupe_bande_hz": NOTCHES,
                     "epoque_s": EPOCH_SECONDS, "ajustement_hz": FIT_RANGE,
                     "pics": PEAK_SETTINGS},
        "versions": {name: version(name) for name in
                     ("numpy", "scipy", "mne", "antropy", "fooof", "numba")},
        "pont": {
            "exposant": BRIDGE_EXPONENTS.tolist(),
            "hfd_mediane": column(np.median, "hfd"),
            "hfd_min": column(np.min, "hfd"),
            "hfd_max": column(np.max, "hfd"),
        },
        "diagnostics": {
            "lzc_mediane": column(np.median, "lzc"),
            "exposant_estime_mediane": column(np.median, "exposant_estime"),
            "exposant_estime_min": column(np.min, "exposant_estime"),
            "exposant_estime_max": column(np.max, "exposant_estime"),
            "r2_mediane": column(np.median, "r2"),
            **{f"taux_faux_pic_{band}": column(lambda v: np.isfinite(v).mean(), f"pic_{band}")
               for band in BANDS},
            **{f"puissance_{band}_mediane": column(np.median, f"puissance_{band}")
               for band in BANDS},
        },
    }


if __name__ == "__main__":
    RESULTS.write_text(json.dumps(calibrate_bridge(), ensure_ascii=False, indent=1) + "\n",
                       encoding="utf-8", newline="\n")
    print(RESULTS)
