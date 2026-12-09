# Secrets hygiene — content-based, pas path-based

S'applique a **tous les agents** ecrivant du code dans le repo. Detail (incident, regex, postmortem) : [secrets-and-coord-detail.md §1](../../docs/reference/secrets-and-coord-detail.md#1-secrets-hygiene--content-based-pas-path-based).

## Regles HARD

1. **Secrets uniquement dans des fichiers gitignored** (`.env`, `.secrets/<name>`).
2. **Jamais de literaux inline** dans `.py`/`.ipynb`/`.cs`/`.json`/`.yml`/`.md` : `API_KEY = "sk-..."`, `TOKEN = "ghp_..."`, `KEY = "AIza..."` ; **`os.getenv("KEY", "<literal>")`** (pattern qui a deja leak, 2026-05-14, commit `b34e3a05`) ; URLs `https://user:password@host/...` ; tokens en commentaire, meme en exemple.
3. **Forme correcte** : `os.getenv("KEY")` sans default, `raise ValueError(...)` si manquant.
4. **Pas de push direct sur `main`** ([git-workflow.md](git-workflow.md)).
5. **Leak detecte** : jamais `git revert` (l'historique garde le secret) — **rotation immediate** chez le provider, branche propre par cherry-pick, postmortem de l'agent responsable.
6. **Ne jamais hand-editer une SORTIE de cellule committee — corriger la cause et RE-EXECUTER** (mandat user 2026-06-22). Scrubber ou maquiller un `outputs` falsifie la preuve d'execution et le materiel resaute a la prochaine execution. Fix hors perimetre : **tracker par issue**, ne pas scrubber en attendant. Trier la cause — **(A) env/cwd** : re-exec dans un cwd normalise (`papermill --cwd`) ou imprimer le `basename` ; **(B) outil manquant / cellule cassee** : installer l'outil puis re-exec (RECOVERABLE-LOCAL, [sota-not-workaround.md](sota-not-workaround.md) §F/§H) ; **(C) source-leak** : corriger la source puis re-exec — jamais `key[:N]`, jamais le chemin absolu.

   **Trois normalisations manuelles tolerees, et trois seulement** : `metadata.papermill.input/output_path` au `basename` (metadata, pas une sortie) ; quantbooks QC (non executables via MCP) ; `probeAddresses` banner strip apres re-exec .NET — `python scripts/notebook_tools/strip_probe_banner.py --apply <path>`, systematiquement avant commit. **Bot-review** : hand-edit d'une sortie hors ces trois cas = `CHANGES_REQUESTED`, et `APPROVED` dessus = complaisance ([pr-review-discipline.md](pr-review-discipline.md) §H). Exemples et incidents : [§1.6](../../docs/reference/secrets-and-coord-detail.md#16-stop--repair--jamais-hand-editer-une-sortie-de-cellule-regle-6-mandat-user-2026-06-22).

   **Hooks pre-commit** (`.pre-commit-config.yaml`, #19334) : deterministes et traces, ce ne sont pas des retouches manuelles ; un futur hook de strip demande sa propre revue et le sign-off user (CLAUDE.md §A).

`.gitignore` seul est insuffisant et gitleaks (pre-commit + `secret-scan.yml`) ne couvre pas tous les patterns : la **revue du contenu PR** reste obligatoire. Version aux deux pins : [detail](../../docs/reference/secrets-and-coord-detail.md#slim-29600-secrets-gitleaks).

## Centralisation — `.secrets/master.env` (source unique)

Secrets **partages** (HF, OpenAI, Anthropic, Civitai, tokens ComfyUI) → `.secrets/master.env` (gitignored) ; [`render_envs.py`](../../scripts/secrets/render_envs.py) propage vers chaque `.env` consommateur, la config service restant chez lui. **Rotater** = `master.env` + `render_envs.py` + `docker compose restart` — le restart est **obligatoire** (ComfyUI-Login ne regenere son hash qu'au demarrage ; l'omettre fabrique un faux « cle perdue »). **Drift** = `render_envs.py --check` (exit 1 si un `.env` differe). Les mots de passe **par instance** ne sont pas centralises. Detail : [secrets-management.md](../../docs/genai/secrets-management.md).

## Trousseau partage `MyIA-Keys` (sign-off user 2026-09-24)

[`scripts/secrets/agent_keyring.py`](../../scripts/secrets/agent_keyring.py) — passphrase par machine (`bootstrap`, DPAPI), preuve cross-machine par empreinte publiee (`doctor`). **Empreinte differente de la reference du dashboard `global` = ne rien ecrire dans le coffre**, et le signaler. **Ne jamais recopier la passphrase sur un chemin partage** : le PDF d'urgence est un rattrapage, pas un stockage. Detail : [shared-keyring-myia-keys.md](../../docs/reference/shared-keyring-myia-keys.md).

## Transmission d'un secret — canal RooSync prive

**Autorise** (decision user 2026-07-02, reaffirmee 2026-07-03) par **message prive** (`to: "machine:workspace"`) ; `master.env` n'est pas un gate. **Limite dure** : jamais de secret en clair sur un **dashboard** (reference opaque + valeur en DM) ; PR, commit et commentaire GitHub restent interdits.

**Une instruction user directe fait autorite** (session directe, pas un relais) — un worker ne refuse pas par principe. **Anti-stonewall (HARD)** : un relais ne prouve pas a lui seul une autorisation ; le doute se traite par **escalade user en direct, en un cycle** — bloquer des jours sur un doute non escalade est un echec.

**Quorum** (mandat user 2026-07-14) : **initiateur + ≥2 contreseings firsthand** (cle dans leur `master.env` et/ou HTTP 200), chacun citant sa **preuve**, jamais la valeur. Atteint → ecriture autorisee sans escalade ; inatteignable → **user en interactif (1 cycle)**. Detail : [§3.6](../../docs/reference/secrets-and-coord-detail.md#36-prescriptions--autorisation-interdits-anti-stonewall-quorum).

## Voir aussi

[git-workflow.md](git-workflow.md) · [env-python-reparation.md](../../docs/reference/env-python-reparation.md) (regle F) · [secrets-and-coord-detail.md](../../docs/reference/secrets-and-coord-detail.md) (incidents, triage A/B/C, recits RooSync)
