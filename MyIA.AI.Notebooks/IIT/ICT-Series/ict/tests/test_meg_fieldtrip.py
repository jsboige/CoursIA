"""Contrats des lecteurs FieldTrip sur des fixtures à en-tête désordonné."""
from pathlib import Path

import numpy as np
import pytest
from scipy.io import loadmat, savemat

from ict.meg_fieldtrip import load_lsd_pair, load_recording, load_sensor_window


def write_session(path: Path, *, labels=('A', 'B'), hdr_labels=('B', 'X', 'A'),
                  types=('meggrad', 'eeg', 'meggrad'), units=('T', 'V', 'T'),
                  fs=4, header_fs=4, times=None, n_samples=8, dtype=float) -> None:
    """Session de trois canaux possibles : A et B en T, X en V, seuls ``labels`` écrits."""
    if times is None:
        times = np.arange(n_samples) / fs
    signals = np.array([np.arange(1, n_samples + 1, dtype=float),
                        10.0 + np.arange(1, n_samples + 1, dtype=float),
                        100.0 + np.arange(1, n_samples + 1, dtype=float)], dtype=dtype)
    savemat(path, {'data': {
        'label': np.array(labels, dtype=object),
        'trial': signals[:len(labels)],
        'time': times, 'fsample': fs,
        'hdr': {'label': np.array(hdr_labels, dtype=object),
                'chantype': np.array(types, dtype=object),
                'chanunit': np.array(units, dtype=object), 'Fs': header_fs},
    }})


def test_header_is_joined_by_label_and_window_copied(tmp_path: Path) -> None:
    path = tmp_path / 'session.mat'
    write_session(path)
    result = load_sensor_window(path, ('B', 'A'), 2, 3)
    np.testing.assert_array_equal(result.values, [[13, 14, 15], [3, 4, 5]])
    assert result.values.flags.owndata
    assert result.sample_rate == 4


@pytest.mark.parametrize('overrides', [
    {'labels': ('A', 'A')},
    {'hdr_labels': ('B', 'B', 'A')},
    {'hdr_labels': ('B', 'X', 'C')},
    {'types': ('meggrad', 'eeg', 'eeg')},
    {'units': ('T', 'V', 'V')},
    {'header_fs': 5},
    {'times': np.arange(8) / 5},
    {'times': np.arange(8).reshape(2, 4) / 4},
    {'times': np.arange(8) / 4 + 1j},
])
def test_rejects_ambiguous_or_incompatible_metadata(tmp_path: Path, overrides: dict) -> None:
    path = tmp_path / 'session.mat'
    write_session(path, **overrides)
    with pytest.raises(ValueError):
        load_sensor_window(path, ('A', 'B'), 0, 4)
    with pytest.raises(ValueError):  # L'enregistrement entier passe par les mêmes contrôles.
        load_recording(path, ('A', 'B'))


def test_pair_requires_identity_and_matching_full_axes(tmp_path: Path) -> None:
    lsd = tmp_path / 'LSD_LSD_010514_1.mat'
    placebo = tmp_path / 'LSD_PLA_010514_1.mat'
    wrong = tmp_path / 'LSD_PLA_010514_2.mat'
    write_session(lsd)
    write_session(placebo)
    left, right = load_lsd_pair(lsd, placebo, ('A',), 0, 4)
    np.testing.assert_array_equal(left.values, right.values)
    with pytest.raises(ValueError, match='Noms de paire'):
        load_lsd_pair(lsd, wrong, ('A',), 0, 4)
    write_session(placebo, labels=('B', 'A'))
    load_lsd_pair(lsd, placebo, ('A',), 0, 4)  # La sélection suit les noms.
    write_session(placebo, labels=('A', 'C'), hdr_labels=('C', 'X', 'A'))
    with pytest.raises(ValueError, match='Axes de capteurs'):
        load_lsd_pair(lsd, placebo, ('A',), 0, 4)


def test_window_bounds_reject_invalid_data(tmp_path: Path) -> None:
    path = tmp_path / 'session.mat'
    write_session(path)
    for start, count in ((-1, 2), (7, 2), (0, 0), (0, 41)):
        with pytest.raises(ValueError):
            load_sensor_window(path, ('A',), start, count)


def test_rejects_non_real_or_non_finite_values(tmp_path: Path) -> None:
    path = tmp_path / 'session.mat'
    write_session(path)
    for bad in (np.complex128(1 + 2j), np.nan):
        data = loadmat(path, simplify_cells=True)['data']
        data['trial'] = data['trial'].astype(complex if np.iscomplexobj(bad) else float)
        data['trial'][0, 0] = bad
        savemat(path, {'data': data})
        with pytest.raises(ValueError, match='non numérique ou non fini'):
            load_sensor_window(path, ('A',), 0, 4)
        write_session(path)


def test_recording_keeps_every_sensor_in_file_order_and_names_the_rest(tmp_path: Path) -> None:
    path = tmp_path / 'session.mat'
    write_session(path, labels=('A', 'B', 'X'), times=np.arange(8) / 4 + 1)
    result = load_recording(path)
    assert result.labels == ('A', 'B')
    assert result.all_labels == ('A', 'B', 'X')
    assert result.excluded == (('X', 'eeg', 'V'),)
    assert result.sample_rate == 4
    assert result.time_origin == 1
    np.testing.assert_array_equal(result.values, [np.arange(1, 9), np.arange(11, 19)])
    assert result.values.flags.owndata


def test_recording_follows_explicit_sensor_order_or_rejects_it(tmp_path: Path) -> None:
    path = tmp_path / 'session.mat'
    write_session(path, labels=('A', 'B', 'X'))
    result = load_recording(path, ('B', 'A'))
    assert result.labels == ('B', 'A')
    np.testing.assert_array_equal(result.values, [np.arange(11, 19), np.arange(1, 9)])
    for labels, message in ((('X',), 'Type ou unité'), (('A', 'A'), 'distinctes'),
                            ((), 'distinctes'), (('Z',), 'Capteur absent')):
        with pytest.raises(ValueError, match=message):
            load_recording(path, labels)


def test_recording_rejects_empty_or_non_finite_sensor_signal(tmp_path: Path) -> None:
    path = tmp_path / 'session.mat'
    write_session(path, n_samples=0)
    with pytest.raises(ValueError):
        load_recording(path)
    write_session(path, labels=('A', 'B', 'X'), n_samples=1)
    with pytest.raises(ValueError):  # squeeze_me supprime l'axe temporel singleton.
        load_recording(path)
    write_session(path, labels=('A', 'B', 'X'))
    data = loadmat(path, simplify_cells=True)['data']
    data['trial'][2, 0] = np.nan  # Canal exclu : sa valeur n'est pas retenue.
    savemat(path, {'data': data})
    assert np.isfinite(load_recording(path).values).all()
    data['trial'][0, 3] = np.nan
    savemat(path, {'data': data})
    with pytest.raises(ValueError, match='non numérique ou non fini'):
        load_recording(path)


def test_recording_keeps_the_storage_type(tmp_path: Path) -> None:
    path = tmp_path / 'session.mat'
    write_session(path, dtype=np.float32)
    assert load_recording(path).values.dtype == np.float32
    assert load_recording(path).values.flags.owndata


def test_recording_requires_at_least_one_sensor(tmp_path: Path) -> None:
    path = tmp_path / 'session.mat'
    write_session(path, types=('eeg', 'eeg', 'eeg'))
    with pytest.raises(ValueError, match='Aucun gradiomètre'):
        load_recording(path)


def test_recording_handles_271_channels_and_reordered_header(tmp_path: Path) -> None:
    path = tmp_path / 'session.mat'
    labels = [f'M{i:03d}' for i in range(271)]
    signals = np.arange(271 * 8, dtype=np.float32).reshape(271, 8)
    savemat(path, {'data': {
        'label': np.array(labels, dtype=object), 'trial': signals,
        'time': np.arange(8) / 1200, 'fsample': 1200,
        'hdr': {'label': np.array(labels[::-1], dtype=object),
                'chantype': np.array(['meggrad'] * 271, dtype=object),
                'chanunit': np.array(['T'] * 271, dtype=object), 'Fs': 1200},
    }})
    result = load_recording(path)
    assert result.labels == tuple(labels)
    assert result.sample_rate == 1200
    assert result.excluded == ()
    np.testing.assert_array_equal(result.values, signals)
