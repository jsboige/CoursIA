"""Tests de l'organe de détection des incrustations vidéo (#30486).

Contrat vérifié ici (celui écrit dans le corps de l'issue) :

  * une vidéo de contrôle à trois plans séparés par deux coupures franches
    REND les deux coupures et les frames correspondantes ;
  * une vidéo sans coupure (plan fixe) rend ZÉRO coupure -- un organe qui
    rend toujours des frames ne trie rien ;
  * le parseur de la sortie ``metadata=print`` lit l'horodatage de l'en-tête
    qui précède le score, jamais celui qui suit.

Les tests qui ont besoin de ffmpeg sont SAUTÉS si ffmpeg est absent : le
dépôt n'installe pas ffmpeg, la machine de l'agent si.
"""
import contextlib
import importlib.util
import io
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path


def _load_organ():
    """Chargement par chemin direct (même raison que
    test_check_latex_control_chars : ambiguïté de paquet entre pytest local
    et la collecte combinée de la CI)."""
    TOOL_PATH = (
        Path(__file__).resolve().parent.parent
        / "bibliography" / "scan_video_overlays.py"
    )
    spec = importlib.util.spec_from_file_location(
        "scan_video_overlays", str(TOOL_PATH)
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


svo = _load_organ()

HAS_FFMPEG = shutil.which("ffmpeg") is not None
HAS_PIL = importlib.util.find_spec("PIL") is not None


def _run(cmd: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(
        cmd, capture_output=True, text=True, encoding="utf-8", errors="replace",
    )


def make_video(path: Path, filters: list[str], duration: int = 1) -> None:
    """Fabrique une vidéo par concaténation de plans pleins.

    ``filters`` est une liste de filtres lavfi ``color=...`` ; chaque plan
    dure ``duration`` seconde. Un plan peut porter un ``drawbox`` : c'est
    l'incrustation (un cartouche sombre sur fond clair), sans police.
    """
    cmd = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-y"]
    for filt in filters:
        cmd += ["-f", "lavfi", "-t", str(duration), "-i", f"{filt}"]
    streams = "".join(f"[{i}]" for i in range(len(filters)))
    graph = f"{streams}concat=n={len(filters)}:v=1:a=0[out]"
    cmd += [
        "-filter_complex", graph, "-map", "[out]",
        "-pix_fmt", "yuv420p", "-r", "25", str(path),
    ]
    proc = _run(cmd)
    if proc.returncode != 0:
        raise AssertionError(f"ffmpeg a échoué : {proc.stderr[-400:]}")


class TestTimeParsing(unittest.TestCase):
    def test_seconds_only(self):
        self.assertEqual(svo.parse_time("45"), 45.0)

    def test_minutes_and_seconds(self):
        self.assertEqual(svo.parse_time("01:44:00"), 6240.0)
        self.assertEqual(svo.parse_time("2:30"), 150.0)

    def test_negative_window_start(self):
        self.assertEqual(svo.parse_time("-00:10"), -10.0)

    def test_garbage_is_refused(self):
        with self.assertRaises(svo.OrganError):
            svo.parse_time("pas une heure")

    def test_format_roundtrip(self):
        self.assertEqual(svo.fmt_time(6240.0), "01:44:00")
        self.assertEqual(svo.fmt_time(6743.99), "01:52:24")


class TestSceneMetadataParser(unittest.TestCase):
    SAMPLE = (
        "frame:0    pts:0       pts_time:0\n"
        "lavfi.scene_score=0.412345\n"
        "frame:1    pts:1024    pts_time:1.024\n"
        "lavfi.scene_score=0.987654\n"
    )

    def test_reads_pairs_of_header_and_score(self):
        cuts = svo.parse_scene_metadata(self.SAMPLE)
        self.assertEqual(len(cuts), 2)
        self.assertAlmostEqual(cuts[0]["t"], 0.0)
        self.assertAlmostEqual(cuts[0]["score"], 0.412345)
        self.assertAlmostEqual(cuts[1]["t"], 1.024)
        self.assertAlmostEqual(cuts[1]["score"], 0.987654)

    def test_header_without_score_is_not_a_cut(self):
        cuts = svo.parse_scene_metadata("frame:0    pts:0       pts_time:0\n")
        self.assertEqual(cuts, [])

    def test_interval_mode_reads_headers_only(self):
        text = "frame:0    pts:0       pts_time:0\nframe:1    pts:0       pts_time:20\n"
        cuts = svo.parse_scene_metadata(text, require_score=False)
        self.assertEqual([c["t"] for c in cuts], [0.0, 20.0])
        self.assertEqual([c["score"] for c in cuts], [0.0, 0.0])


@unittest.skipUnless(HAS_FFMPEG, "ffmpeg absent de la machine")
class TestSyntheticVideo(unittest.TestCase):
    """Le cas synthétique du contrat : trois plans, deux coupures.

    Les plans sont BLANC / NOIR / BLANC, et non rouge / vert / bleu : le
    score ``scene`` de ffmpeg n'est pas une similarité continue, et sur
    des aplats il ne rend AUCUN score pour rouge -> vert, même avec un
    seuil de 0.0001 -- mesuré. Le contre-témoin de cette limite a son
    propre test plus bas.
    """

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="svo-test-"))
        self.video = self.tmp / "trois_plans.mp4"
        make_video(
            self.video,
            [
                "color=c=white:s=320x180:r=25",
                "color=c=black:s=320x180:r=25",
                "color=c=white:s=320x180:r=25",
            ],
        )

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_two_hard_cuts_are_found(self):
        cuts = svo.detect_cuts(self.video, threshold=0.30)
        self.assertEqual(len(cuts), 2, [c["t"] for c in cuts])
        self.assertAlmostEqual(cuts[0]["t"], 1.0, delta=0.2)
        self.assertAlmostEqual(cuts[1]["t"], 2.0, delta=0.2)
        for cut in cuts:
            self.assertGreater(cut["score"], 0.30)

    def test_uniform_colour_transitions_do_not_give_a_continuous_score(self):
        """Limite mesurée du score ``scene`` : il n'est PAS une similarité
        continue. Sur des plans de couleur UNIFORME, ffmpeg rend 1.0
        (blanc -> noir), 0.4 (vert -> bleu), ou AUCUN score (rouge ->
        vert), même avec un seuil de 0.0001. L'organe doit le dire plutôt
        que le masquer : sur une vraie vidéo, une incrustation remplace le
        plan et score 1.0."""
        rbg = self.tmp / "rgb.mp4"
        make_video(
            rbg,
            [
                "color=c=red:s=320x180:r=25",
                "color=c=green:s=320x180:r=25",
                "color=c=blue:s=320x180:r=25",
            ],
        )
        # rouge -> vert (t = 1 s) : aucun score, à n'importe quel seuil
        # mesurable -- la coupure vert -> bleu (t = 2 s), elle, sort.
        lowest = svo.detect_cuts(rbg, threshold=0.0001)
        self.assertEqual([c["t"] for c in lowest], [2.0])
        # au seuil par défaut, la même coupure, avec son score exact.
        cuts = svo.detect_cuts(rbg, threshold=0.30)
        self.assertEqual([c["t"] for c in cuts], [2.0])
        self.assertAlmostEqual(cuts[0]["score"], 0.40, places=3)

    def test_static_plan_has_no_cut(self):
        static = self.tmp / "plan_fixe.mp4"
        make_video(static, ["color=c=gray:s=320x180:r=25"], duration=3)
        cuts = svo.detect_cuts(static, threshold=0.30)
        self.assertEqual(cuts, [], "un plan fixe ne doit rendre aucune coupure")

    def test_overlay_plan_is_detected(self):
        """Un cartouche posé en plein plan (fond clair, bande de texte
        sombre) est une coupure franche : c'est la signature que le
        Concern désigne."""
        overlay = self.tmp / "incrustation.mp4"
        make_video(
            overlay,
            [
                "color=c=gray:s=320x180:r=25",
                "color=c=white:s=320x180:r=25,drawbox=x=40:y=80:w=240:h=20:color=black:t=fill",
                "color=c=gray:s=320x180:r=25",
            ],
        )
        cuts = svo.detect_cuts(overlay, threshold=0.30)
        self.assertEqual(len(cuts), 2, [(c["t"], c["score"]) for c in cuts])

    def test_window_restricts_the_scan(self):
        """La fenêtre 1,5 s -> 2,5 s ne contient que la seconde coupure ;
        son horodatage rendu est ABSOLU (2,0 s), pas relatif (0,5 s)."""
        cuts = svo.detect_cuts(self.video, threshold=0.30, start=1.5, end=2.5)
        self.assertEqual(len(cuts), 1, [c["t"] for c in cuts])
        self.assertAlmostEqual(cuts[0]["t"], 2.0, delta=0.2)

    def test_window_end_before_start_is_refused(self):
        with self.assertRaises(svo.OrganError):
            svo.detect_cuts(self.video, start=2.5, end=1.5)

    def test_interval_mode_samples_regularly(self):
        """Une frame par seconde : trois échantillons à 0, 1 et 2 s, sans
        score (le mode intervalle n'en produit pas)."""
        cuts = svo.detect_cuts(self.video, interval=1.0)
        self.assertEqual([c["t"] for c in cuts], [0.0, 1.0, 2.0])
        self.assertEqual([c["score"] for c in cuts], [0.0, 0.0, 0.0])

    @unittest.skipUnless(HAS_PIL, "Pillow absent de la machine")
    def test_full_pass_writes_manifest_and_sheets(self):
        out = self.tmp / "out"
        manifest = svo.run(self.video, out, threshold=0.30)
        self.assertEqual(manifest["cuts_detected"], 2)
        self.assertTrue((out / "manifest.json").exists())
        self.assertEqual(len(manifest["sheets"]), 1)
        sheet = Path(manifest["sheets"][0])
        self.assertTrue(sheet.exists() and sheet.stat().st_size > 0)
        for entry in manifest["entries"]:
            self.assertIsNotNone(entry["after_path"])
            self.assertTrue(Path(entry["after_path"]).exists())
            self.assertTrue(entry["time"].count(":") == 2)

    @unittest.skipUnless(HAS_PIL, "Pillow absent de la machine")
    def test_select_writes_the_chosen_frames(self):
        out = self.tmp / "out-select"
        manifest = svo.run(self.video, out, threshold=0.30, selected=[1])
        self.assertEqual(len(manifest["selected"]), 1)
        self.assertTrue(Path(manifest["selected"][0]).exists())


def _manifest(out: Path, entries: list[dict]) -> Path:
    """Manifeste de la forme qu'écrit ``run``, sans ffmpeg."""
    frames = out / "frames"
    frames.mkdir(parents=True, exist_ok=True)
    for entry in entries:
        path = frames / f"f{entry['index']:04d}_after.jpg"
        path.write_bytes(b"\xff\xd8\xff\xe0" + bytes([entry["index"]]))
        entry.setdefault("after_path", str(path))
        entry.setdefault("time", svo.fmt_time(entry["t"]))
        entry.setdefault("score", 1.0)
    manifest = {
        "video": "synthetique.mp4", "video_bytes": 1, "mode": "scene",
        "threshold": 0.30, "analysis_width": 320,
        "window": {"from": None, "to": None},
        "cuts_detected": len(entries), "entries": entries,
        "sheets": ["sheet_01.jpg"], "selected": [],
    }
    svo.write_manifest(manifest, out)
    return out


class TestTocAndReuse(unittest.TestCase):
    """Les deux modes de lecture du manifeste déjà écrit : ``--toc`` et le
    réemploi par ``--select``. Aucun n'appelle ffmpeg."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="svo-toc-"))
        self.out = _manifest(self.tmp / "out", [
            {"index": 1, "t": 2.0, "score": 1.0},
            {"index": 2, "t": 12.5, "score": 0.42},
            {"index": 3, "t": 30.0, "score": 0.55, "duplicate_of_previous": True},
            {"index": 4, "t": 75.25, "score": 0.87},
        ])

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def _main(self, argv):
        buf, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(err):
            rc = svo.main(argv)
        return rc, buf.getvalue().splitlines(), err.getvalue()

    def test_toc_lists_one_short_line_per_frame(self):
        rc, lines, _ = self._main(["--out", str(self.out), "--toc"])
        self.assertEqual(rc, 0)
        self.assertEqual(lines[0], "#0001 00:00:02 s=1.00")
        self.assertEqual(lines[1], "#0002 00:00:12 s=0.42")
        self.assertEqual(lines[2], "#0004 00:01:15 s=0.87")
        self.assertIn("frames=3 doublons_masques=1 planches=1", lines[-1])

    def test_toc_window_keeps_only_the_cuts_inside(self):
        rc, lines, _ = self._main([
            "--out", str(self.out), "--toc", "--from", "00:00:10", "--to", "00:00:40",
        ])
        self.assertEqual(rc, 0)
        self.assertEqual(lines[0], "#0002 00:00:12 s=0.42")
        self.assertIn("frames=1 doublons_masques=1", lines[-1])

    def test_toc_without_manifest_is_an_error(self):
        rc, _, err = self._main(["--out", str(self.tmp / "vide"), "--toc"])
        self.assertEqual(rc, 2)
        self.assertIn("aucun manifeste", err)

    def test_toc_and_select_are_not_combined(self):
        rc, _, err = self._main(["--out", str(self.out), "--toc", "--select", "1"])
        self.assertEqual(rc, 2)
        self.assertIn("--toc", err)

    def test_select_reuses_the_manifest_without_ffmpeg(self):
        original_run, original_ffmpeg = svo._run, svo._ffmpeg

        def forbidden(*args, **kwargs):
            raise AssertionError("ffmpeg ne doit pas etre appele sur un reemploi")

        svo._run = forbidden
        svo._ffmpeg = forbidden
        try:
            rc, lines, _ = self._main(["--out", str(self.out), "--select", "1,4"])
        finally:
            svo._run, svo._ffmpeg = original_run, original_ffmpeg
        self.assertEqual(rc, 0)
        self.assertTrue(lines[0].startswith("manifeste_reemploi frames=4 retenues=2"))
        for idx in (1, 4):
            self.assertTrue((self.out / "selected" / f"selected_{idx:04d}.jpg").exists())
        manifest = json.loads((self.out / "manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(len(manifest["selected"]), 2)

    def test_select_reuse_refuses_scan_options(self):
        rc, _, err = self._main([
            "--out", str(self.out), "--select", "1", "--from", "00:00:05",
        ])
        self.assertEqual(rc, 2)
        self.assertIn("--rescan", err)

    def test_select_reuse_names_unknown_indices(self):
        rc, _, err = self._main(["--out", str(self.out), "--select", "1,9"])
        self.assertEqual(rc, 2)
        self.assertIn("9", err)
        self.assertTrue((self.out / "selected" / "selected_0001.jpg").exists())

    def test_rescan_without_video_is_an_error(self):
        rc, _, err = self._main(["--out", str(self.out), "--select", "1", "--rescan"])
        self.assertEqual(rc, 2)

    def test_full_pass_requires_the_video(self):
        rc, _, err = self._main(["--out", str(self.tmp / "neuf")])
        self.assertEqual(rc, 2)
        self.assertIn("--video", err)

    @unittest.skipUnless(HAS_FFMPEG and HAS_PIL, "ffmpeg ou Pillow absent")
    def test_select_after_a_full_pass_does_not_rescan(self):
        video = self.tmp / "trois_plans.mp4"
        make_video(video, [
            "color=c=white:s=320x180:r=25",
            "color=c=black:s=320x180:r=25",
            "color=c=white:s=320x180:r=25",
        ])
        out = self.tmp / "out-reel"
        manifest = svo.run(video, out, threshold=0.30)
        self.assertEqual(manifest["cuts_detected"], 2)
        calls = {"n": 0}
        original_run = svo._run

        def counting(cmd, timeout: int = 3600):
            calls["n"] += 1
            return original_run(cmd, timeout=timeout)

        svo._run = counting
        try:
            rc = svo.main(["--out", str(out), "--select", "2"])
        finally:
            svo._run = original_run
        self.assertEqual(rc, 0)
        self.assertEqual(calls["n"], 0)
        self.assertTrue((out / "selected" / "selected_0002.jpg").exists())


if __name__ == "__main__":
    unittest.main()
