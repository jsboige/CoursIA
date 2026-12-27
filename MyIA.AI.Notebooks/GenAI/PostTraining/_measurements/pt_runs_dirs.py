"""Dossiers de travail hors depot des mesures PT-18 et PT-23."""
import os


def runs_dir(variable: str, chemin_windows: str, nom_compte: str) -> str:
    """La variable d'environnement d'abord ; sinon, sous Windows, le chemin du
    poste d'origine ; sinon un dossier du compte (`~/<nom_compte>`).
    """
    valeur = os.environ.get(variable)
    if valeur:
        return os.path.expanduser(valeur)
    if os.name == "nt":
        return chemin_windows
    return os.path.join(os.path.expanduser("~"), nom_compte)


def pt18_runs_dir() -> str:
    return runs_dir("PT18_RUNS_DIR", "D:/dev/pt18_runs", "pt18_runs")


def pt23_runs_dir() -> str:
    return runs_dir("PT23_RUNS_DIR", "D:/dev/pt23_runs", "pt23_runs")
