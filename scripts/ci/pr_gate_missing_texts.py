"""Libellés, marqueurs et textes de remède du détecteur de gate absent (#10928).

Sortis de ``pr_gate_missing.py`` pour que ce détecteur reste sous le plafond de
taille des scripts (``scripts/tests/test_script_size_ratchet.py``) : la classe
« verdict POSTé », mesurée sur #30051, y a ajouté ses textes.

Contrainte de déploiement : ``pr_gate_missing.py`` importe ce module, et le
balayage horaire l'exécute depuis un checkout éparpillé qui ne matérialise que
les fichiers listés dans ``.github/workflows/pr-gate-stale-sweep.yml`` (étape
« Checkout sparse »). Ce module y figure donc aussi -- le retirer de cette
liste arrête le balayage sur une importation qui échoue, et plus rien n'est
étiqueté.

Que des constantes : ni réseau ni argument, pour que ``classify`` et
``prescribe`` restent des fonctions pures.
"""

LABEL_DEFAULT = "pr-gate-missing"
LABEL_BOT_DEFAULT = "pr-gate-missing-bot"
LABEL_COLOR = "b60205"  # red -- "invisible required-context blocker, needs a push"
LABEL_BOT_COLOR = "d93f0b"  # orange -- "structural bot case (GITHUB_TOKEN anti-recursion)"
# GitHub rejette toute description de label de plus de 100 caracteres, et
# `ensure_label` avalait ce refus (mesure #15621 : 108 c ici, 121 c et 145 c
# plus bas -- les trois labels etaient absents du depot tandis que le sweep
# lisait `mode=apply`). La limite est epinglee par
# `test_label_descriptions_within_github_limit` : elles derivent facilement.
LABEL_DESC = ("PR gate absent du rollup: contexte requis jamais rapporte, "
              "PR bloquee, checks verts (#10928)")
LABEL_BOT_DESC = ("PR du bot sans PR gate: un push GITHUB_TOKEN ne cree pas "
                  "de workflow run -- merge admin (#10928)")

# Issue #14477 (cause 5, mesuree 2026-09-03 sur #14220) : une PR en conflit
# avec main ne recoit AUCUN run `pull_request` -- GitHub ne calcule pas de
# merge-ref, donc ne dispatche rien. La re-poussee a vide, remede des causes
# 1/3/4, y est INERTE (mesuree : un commit vide sous identite humaine n'a cree
# aucun run). Label distinct : le remede n'est pas un push, c'est un conflit.
LABEL_CONFLICT_DEFAULT = "pr-gate-conflict"

# #16624 -- cap on automatic retarget remediations per pass. Each dispatch
# parks an ephemeral runner for a short aggregation and posts one comment's
# worth of notification; the measured population was 1 PR, and a burst of
# retargets arriving together would otherwise fire them all in one sweep.
MAX_AUTO_REMEDIATE = 5
# Causes dont le rattrapage passe par le dispatch de pr-gate-rerun.yml.
# Le plafond MAX_AUTO_REMEDIATE est partage entre ces causes sur chaque passe.
# retarget : #16624. bot : mesure #28962 (2026-12-01) -- le dispatch a pose
# le verdict sur la tete d'un PR bot (#29482, 06:34Z) la ou le conseil seul
# la laissait sans gate pendant 15 h.
AUTO_REMEDIATE_CAUSES = ("retarget", "bot")
LABEL_CONFLICT_COLOR = "fdd0a2"  # saumon -- "PR dirty, remede = resoudre le conflit"
LABEL_CONFLICT_DESC = ("PR gate absent: PR en conflit avec main, aucun run "
                       "pull_request tant que le conflit dure (#14477)")

# La classe mesuree le 2026-12-04 sur #30051 : un `PR gate` VERT est present
# dans le rollup, mais il a ete cree par l'API Checks (`details_url` en
# `/runs/<id>`, `external_id` vide, `started_at == completed_at`, suite
# etrangere) et AUCUN run de `.github/workflows/pr-gate.yml` n'existe sur la
# tete. GitHub ne compte pas ce check comme le contexte requis : la PR reste
# `BLOCKED` alors que `mergeable=MERGEABLE` et `reviewDecision=APPROVED`.
# `classify()` lisait le FOLD (`GATE_NAME in rollup_names`) et rendait donc
# `has_gate` -- la classe n'etait jamais signalee, et le remede automatique du
# sweep (dispatch de pr-gate-rerun.yml, qui POSTe) ne fait que recreer le meme
# check synthetique. Population mesuree : 163 PRs ouvertes base=main non
# brouillon, #30051 seul cas synthetique, 0 PR CLEAN/UNSTABLE sans run reel
# vert, 0 des 40 dernieres PRs mergees sans run reel.
LABEL_SYNTHETIC_DEFAULT = "pr-gate-synthetic"
LABEL_SYNTHETIC_COLOR = "5319e7"  # violet -- "verdict vert POSTe, contexte requis non satisfait"
LABEL_SYNTHETIC_DESC = ("PR gate vert mais POSTe hors run de workflow: "
                        "contexte requis non satisfait (#10928)")

# The exact check-run name posted by pr_gate.py --self-name "PR gate" and
# required by main's branch protection. Renaming here silently detaches the
# detector (same invariant as pr-gate.yml: keep the string stable).
GATE_NAME = "PR gate"

# Le segment qui distingue un check-run ne d'un JOB DE WORKFLOW d'un check-run
# cree par l'API Checks (POST). Meme tell que `pr_gate.py::_foreign_suite_detail`
# (#21505) : une URL de details qui ne porte pas `/actions/runs/` signale une
# suite etrangere. Mesure #30051 (2026-12-04) : `details_url` =
# `https://github.com/jsboige/CoursIA/runs/144641126563`, `external_id` vide,
# 0 s de duree, alimente en `output.title` -- signature d'un POST.
GATE_REAL_SEGMENT = "/actions/runs/"

# Le bot du depot n'a pas UNE orthographe : elle depend de l'API qui le rend.
# Mesure #15758 (2026-09-12, sur #15678) : REST -- la source du collecteur,
# `/pulls` puis `.user.login` -- ecrit `github-actions[bot]` ; GraphQL (`gh pr
# view --json author`) ecrit `app/github-actions` ; le champ brut
# `author.login` ecrit `github-actions`. La constante unique d'origine portait
# l'orthographe GraphQL pendant que le collecteur lisait en REST, donc
# l'egalite etait fausse pour TOUTE PR du bot : `bot_missing` et la cause
# `bot` etaient structurellement inatteignables. Les trois orthographes
# mesurees sont ici, comme dans les autres organes qui lisent un auteur
# (`ci/guard_comment_upsert.py` GUARD_BOT_LOGINS, `pick_idle_grain.py`
# AUTOMATION_AUTHORS, `scripts/coordination/review_coverage.py`).
BOT_LOGINS = frozenset({"app/github-actions", "github-actions[bot]",
                        "github-actions"})


# Marker framing the advisory comment, so re-runs can find and update it.
COMMENT_MARKER_START = "<!-- PR-GATE-MISSING:START -->"
COMMENT_MARKER_END = "<!-- PR-GATE-MISSING:END -->"

# Titre du commentaire : deux classes, deux titres. La classe synthetique
# (#30051) a bien un `PR gate` DANS le rollup -- titrer « absent du rollup »
# serait faux et enverrait la lane chercher un check qui existe.
COMMENT_TITLE_ABSENT = "## PR gate absent du rollup (advisory, #10928)"
COMMENT_TITLE_SYNTHETIC = ("## PR gate present mais POSTe hors run de workflow "
                           "(advisory, #10928)")

# Issue #14477 -- the remediation is now CAUSE-DEPENDENT (design-gate tranche
# par le coordinateur, acceptance : "la prescription est fonction de la cause,
# jamais un texte unique"). Une re-poussee a vide est le bon remede pour
# `skip_ci` / `retarget`, le MAUVAIS pour `conflict` (inerte, mesuree #14220).
# Les textes doivent nommer la cause mesuree, jamais une cause supposee --
# `prescribe()` produit le detail, `remediation_for()` le texte.

REMEDIATION_SKIP_CI = (
    "`PR gate` est absent du rollup de cette PR : elle est bloquee par un "
    "contexte requis qui n'a jamais ete rapporte, malgre des checks verts "
    "(issue #10928). Cause mesuree : le **message** du commit de tete porte "
    "le marqueur de saut de CI (`[skip ci]`) -- dans le **sujet** ou dans le "
    "**corps** (mesure du 2026-12-17, PR #32498 : le marqueur cite en clair "
    "dans la prose du corps a eteint les 16 runs `pull_request` de la PR ; "
    "apres un amend du message seul, a diff de code identique, les 16 runs "
    "sont reapparus) -- GitHub a ignore tous les workflows `pull_request`.\n\n"
    "- Remede : **un nouveau push** dont le message ne porte pas le marqueur.\n"
    "  - marqueur dans le **corps** : un **amend du message** suffit, aucun "
    "changement de code (`git commit --amend -F <message>` puis "
    "`git push --force-with-lease`) ;\n"
    "  - marqueur dans le **sujet** : un commit a message nu "
    "(`git merge origin/main` puis push).\n"
    "- `close` / `reopen` **ne relance rien** : seul un evenement `synchronize` "
    "refait partir les workflows `pull_request`."
)

REMEDIATION_CONFLICT = (
    "`PR gate` est absent du rollup de cette PR car elle est **en conflit "
    "avec `main`** (`mergeable_state = dirty`). Tant que le conflit n'est pas "
    "resolu, GitHub ne calcule pas de merge-ref, donc n'emet AUCUN workflow "
    "`pull_request` -- une re-poussee a vide est inerte (mesuree sur #14220, "
    "2026-09-03 : un commit vide sous identite humaine n'a cree aucun run, "
    "issue #14477 cause 5).\n\n"
    "- Remede : resoudre le conflit -- `git merge origin/main`, resolution "
    "deliberee, push.\n"
    "- Ne pas depenser un commit vide : il ne sera pas lu tant que la PR "
    "reste `dirty`."
)

REMEDIATION_RETARGET = (
    "`PR gate` est absent du rollup de cette PR : sa base a change apres son "
    "dernier run `pull_request` (issue #14477 cause 4). Le retarget emet "
    "l'action `edited`, que pr-gate.yml n'ecoute pas (types par defaut "
    "`opened` / `synchronize` / `reopened`, et `edited` y est tenu hors types "
    "de facon deliberee -- #16624 rev. ai-01 2026-09-18 : un job-level guard "
    "emettrait un check-run `skipped` homonyme qui, en latest-wins, "
    "recouvrirait un verdict et debloquerait une PR rouge). Aucune fenetre "
    "n'a donc rerendu le check -- le rattrapage passe par ce balayage.\n\n"
    "- Remede qui DEBLOQUE : **`gh pr close N && gh pr reopen N` depuis un "
    "token UTILISATEUR** -- `reopened` EST un type de declenchement par "
    "defaut ; mesure sur #16574 (2026-09-18, issue #16624) : tete inchangee, "
    "`reviewDecision` conserve, DWELL non reset, run du gate parti dans la "
    "minute. Le meme geste fait par un token bot (GITHUB_TOKEN) est INERT -- "
    "l'anti-recursion GitHub ne cree aucun run.\n"
    "- **Le dispatch de ce balayage ne DEBLOQUE PAS** : il poste aussi "
    "`pr-gate-rerun.yml` pour la tete (`gh workflow run pr-gate-rerun.yml -f "
    "pr_number=... -f head_sha=...`), un `workflow_dispatch` qui calcule un "
    "verdict (meme `pr_gate.py` que le gate reel, jamais asserte) et le POSTE "
    "hors de tout run de `pr-gate.yml`. Ce check vert ne satisfait pas le "
    "contexte requis (mesure #30051, 2026-12-04 : `BLOCKED` plusieurs heures "
    "avec un seul `PR gate` POSTe) ; la PR passe au balayage suivant en classe "
    "`pr-gate-synthetic`, avec le remede de cette classe.\n"
    "- Remede lourd (valide mais cher) : **commit vide a arbre identique** "
    "(declenche un `synchronize` sans toucher au contenu) -- la nouvelle tete "
    "RESET le DWELL et invalide un `APPROVED` exact-head (re-review due, "
    "#16624) : ne le preferer que si le close/reopen utilisateur est "
    "impossible. Mesure d'efficacite sur #14441 : 7 runs -> 31 runs, le `PR "
    "gate` et `Secret Scan` sont re-dispatchs.\n"
    "  TREE=$(git rev-parse HEAD^{tree}); PARENT=$(git rev-parse HEAD)\n"
    "  NEW=$(git commit-tree $TREE -p $PARENT -m 'chore: wake pull_request workflows after base retarget')\n"
    "  git push origin $NEW:<branche>\n"
)

REMEDIATION_SYNTHETIC = (
    "`PR gate` est **present et vert** dans le rollup de cette PR, et elle est "
    "pourtant `BLOCKED` : le verdict a ete POSTe par l'API Checks "
    "(`details_url` sans `/actions/runs/`, `external_id` vide, duree 0 s) et "
    "**aucun run de `.github/workflows/pr-gate.yml` n'existe sur la tete**. "
    "Ce check ne compte pas comme le contexte requis.\n\n"
    "- Mesure sur #30051 (2026-12-04) : le seul contexte requis de `main` est "
    "`PR gate` (toute autre exigence de protection desactivee, 0 regle "
    "active), `mergeable=MERGEABLE`, `reviewDecision=APPROVED`, un seul `PR "
    "gate` vert et POSTe, etat `BLOCKED` stable plusieurs heures apres le "
    "POST.\n"
    "- Controle de population : 163 PRs ouvertes base=main non brouillon, "
    "#30051 seul cas ; 450 PRs mergees sur 9 jours, 0 mergee avec un gate POSTe "
    "seul ; les 8 PRs reciblees n'ont ete mergees qu'apres un push.\n"
    "- **Ne PAS re-dispatcher `pr-gate-rerun.yml`** : ce harnais POSTe un "
    "verdict, il recree donc le meme check synthetique.\n"
    "- Remede qui produit un run REEL (les types de `pr-gate.yml` sont "
    "`opened` / `synchronize` / `reopened` / `ready_for_review`) :\n"
    "  1. **`gh pr close N && gh pr reopen N` depuis un token UTILISATEUR** "
    "-- `reopened` est un type par defaut ; tete inchangee, `reviewDecision` "
    "conserve, DWELL non reset, run parti dans la minute (mesure sur #16574, "
    "#16624). Par un token bot : inerte.\n"
    "  2. **un push sur la branche** (`synchronize`) -- un commit vide a arbre "
    "identique suffit ; il RESET le DWELL et invalide un `APPROVED` "
    "exact-head (re-review due) :\n"
    "     TREE=$(git rev-parse HEAD^{tree}); PARENT=$(git rev-parse HEAD)\n"
    "     NEW=$(git commit-tree $TREE -p $PARENT -m 'chore: wake pr-gate after retarget')\n"
    "     git push origin $NEW:<branche>\n"
    "- Si le sujet du commit de tete porte `[skip ci]`, le close/reopen est "
    "inerte aussi : seul un push dont le message ne porte pas le token "
    "repart.\n"
    "- La cause de l'absence de run est celle du retarget : `edited` n'est pas "
    "un type de declenchement de `pr-gate.yml` (deliberement, #16624), donc un "
    "changement de base n'emet aucun run.\n"
)

REMEDIATION_UNKNOWN = (
    "`PR gate` est absent du rollup de cette PR et **la cause n'est pas "
    "determinee** : les mesures suivantes ont ete faites, aucune ne tranche.\n"
    "- `mergeable_state` = {ms} (pas `dirty`) ;\n"
    "- aucun evenement `base_ref_changed` dans la timeline ;\n"
    "- le message du commit de tete (sujet **et** corps) ne porte pas le "
    "marqueur de saut de CI ;\n"
    "- auteur : {author} (pas une PR bot).\n\n"
    "Un remede au hasard coute un commit sans effet (issue #14477 : la "
    "prescription est fonction de la cause). Signaler ce cas sur le dashboard "
    "de coordination pour investigation manuelle -- c'est le cas non "
    "identifie #10902 qui reste en suspens."
)

REMEDIATION_BOT = (
    "PR ouverte par le bot du depot (son login est nomme dans la ligne "
    "« Cause mesuree » ci-dessous ; il s'ecrit `github-actions[bot]` en REST et "
    "`app/github-actions` en GraphQL) sans `PR gate` dans son "
    "rollup (issue #10928).\n\n"
    "- Ce balayage dispatch une aggregation pour la tete (`gh workflow run "
    "pr-gate-rerun.yml -f pr_number=... -f head_sha=...`) : le verdict POSTE "
    "est calcule par le meme `pr_gate.py` que le gate reel, jamais asserte "
    "(#28962, 2026-12-01 : `PR gate` en succes POSTe sur la tete `c63fd992acc` "
    "de #29482 a 06:34Z).\n"
    "- Ce check POSTE est lisible mais **ne DEBLOQUE PAS** : #29482 est restee "
    "ouverte deux jours de plus et a ete mergee le 2026-12-03 sur une tete "
    "ULTERIEURE (`09665ecfcfd0`), porteuse d'un run REEL. Le run REEL vient "
    "d'un push du bot (`synchronize`) ; a defaut, `gh pr close N && gh pr "
    "reopen N` depuis un token UTILISATEUR. Un `close` / `reopen` fait par le "
    "token du bot ne relance rien.\n"
)
