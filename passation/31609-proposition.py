"""Un job ADMIS qui echoue : un vrai sous-processus, lance par le lanceur.

La meme commande est lancee deux fois : avant et apres reparation de sa
cause. Aucun chemin absolu dans la commande : l'enfant travaille dans un
dossier temporaire et nomme son fichier en relatif.
"""
COMMANDE_JOB = "print('octets lus :', len(open('poids.bin', 'rb').read()))"


def lancer_dans(dossier: Path, nom: str) -> tuple[int, str]:
    """Lance le job sous le lanceur ; rend (code de retour, journal affichable)."""
    journal = dossier / nom
    fini = subprocess.run(
        [
            sys.executable, str(LANCEUR),
            "--limit-gib", "1",
            "--reserve-gib", "0.5",
            "--job-memory-limit-gib", "1",
            "--max-commit-charge-pct", "100",
            "--poll", "1",
            "--log", str(journal),
            "--", sys.executable, "-c", COMMANDE_JOB,
        ],
        cwd=dossier, capture_output=True, text=True, encoding="utf-8",
    )
    trace = journal.read_text(encoding="utf-8", errors="replace")
    return fini.returncode, trace.replace(str(journal), "<journal>")


with tempfile.TemporaryDirectory() as brouillon:
    dossier = Path(brouillon)
    code_echec, journal_echec = lancer_dans(dossier, "echec.log")
    print("Avant reparation -- code de retour : %d" % code_echec)
    for ligne in journal_echec.splitlines():
        print("  " + ligne)

    # La cause est nommee par la trace : le fichier manque. On le fournit,
    # puis on relance la MEME commande.
    (dossier / "poids.bin").write_bytes(bytes(16))
    code_repare, journal_repare = lancer_dans(dossier, "repare.log")
    print()
    print("Apres reparation -- code de retour : %d" % code_repare)
    for ligne in journal_repare.splitlines():
        print("  " + ligne)
