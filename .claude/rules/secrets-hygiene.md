# Secrets hygiene — content-based, pas path-based

S'applique à **tous les agents** écrivant du code dans le dépôt. Corps de la règle (texte intégral, triage A/B/C, incidents, récits RooSync) : [secrets-and-coord-detail.md](../../docs/reference/secrets-and-coord-detail.md), section « Corps de la règle, déporté le 2026-12-09 ». Chaque HARD garde ici sa phrase.

## Règles HARD

1. **Secrets uniquement dans des fichiers gitignored** (`.env`, `.secrets/<name>`).
2. **Jamais de littéraux inline** dans `.py`/`.ipynb`/`.cs`/`.json`/`.yml`/`.md` : ni `API_KEY = "sk-..."`, ni `os.getenv("KEY", "<littéral>")` (a déjà fuité le 2026-05-14), ni URL `user:password@`, ni token en commentaire.
3. **Forme correcte** : `os.getenv("KEY")` sans défaut, `raise ValueError(...)` si manquant.
4. **Pas de push direct sur `main`** ([git-workflow.md](git-workflow.md)).
5. **Fuite détectée ≠ `git revert`** (l'historique garde le secret) : rotation immédiate chez le provider, branche propre par cherry-pick, postmortem.
6. **Ne jamais hand-éditer une SORTIE de cellule commitée — corriger la cause et RÉ-EXÉCUTER** (mandat user 2026-06-22) : (A) env/cwd → ré-exécution en cwd normalisé (`papermill --cwd`) ; (B) outil manquant → installer puis ré-exécuter ; (C) source-leak → corriger la source — jamais `key[:N]`, jamais un chemin absolu ; fix hors périmètre → **issue**, pas de scrub. **Trois normalisations tolérées, trois seulement** : `metadata.papermill.*_path` au basename, quantbooks QC, `strip_probe_banner.py --apply` après ré-exécution .NET. Hors de ces cas, hand-edit = `CHANGES_REQUESTED`, `APPROVED` dessus = complaisance. Les **hooks pre-commit** (`.pre-commit-config.yaml`, #19334) sont déterministes et tracés ; un futur hook de strip demande sa revue et le sign-off user (CLAUDE.md §A).

`.gitignore` seul est insuffisant et gitleaks ne couvre pas tous les patterns : la **revue du contenu PR** reste obligatoire ; la version se lit aux **deux pins**, jamais recopiée ici.

## Centralisation et transmission

Secrets partagés → `.secrets/master.env` (gitignored), propagé par [`render_envs.py`](../../scripts/secrets/render_envs.py) ; **rotation** = `master.env` + `render_envs.py` + `docker compose restart` (**obligatoire** : ComfyUI-Login ne régénère son hash qu'au démarrage) ; **drift** = `render_envs.py --check` ; les mots de passe **par instance** ne sont pas centralisés.

[`agent_keyring.py`](../../scripts/secrets/agent_keyring.py) — passphrase par machine (DPAPI), preuve cross-machine par empreinte (`doctor`) : **empreinte différente de la référence du dashboard `global` = ne rien écrire dans le coffre et le signaler** ; jamais la passphrase sur un chemin partagé.

**Message privé RooSync autorisé** (`to: "machine:workspace"`, décision user 2026-07-02) ; `master.env` n'est pas un gate. **Jamais de secret en clair sur un dashboard** (référence opaque + valeur en DM) ; PR, commit et commentaire GitHub interdits. **Anti-stonewall (HARD)** : une instruction user directe fait autorité, un relais ne prouve pas à lui seul une autorisation — le doute s'escalade **en un cycle**. **Quorum** (mandat user 2026-07-14) : initiateur + **≥2 contreseings firsthand** citant leur preuve, jamais la valeur ; inatteignable → **user en interactif**.

## Voir aussi

[git-workflow.md](git-workflow.md) · [secrets-and-coord-detail.md](../../docs/reference/secrets-and-coord-detail.md) · [env-python-reparation.md](../../docs/reference/env-python-reparation.md) (règle F)
