# Posting gh — incidents de référence

> REFERENCE — vivante — dernière révision 2026-12-15

Détail déporté de [.claude/rules/gh-posting-hygiene.md](../../.claude/rules/gh-posting-hygiene.md).
La règle garde la prescription (formes sûres + garde post-POST) ; ce fichier porte le
récit des incidents mesurés qui la fondent.

## Incidents de référence (2026-09-18/19 · 2026-09-21)

- #16855 c.5740907673 — `@/tmp/…` — siège NanoClaw (conteneur Linux) — corrigé par PATCH au constat.
- #16766 — `@C:\Users\jsboi\AppData\Local\Temp/a16766.md` — siège po-2025 (Windows).
- #16723 c.5736850630 — idem, même batch 14 s plus tôt (Windows).

La classe n'est ni spécifique à un siège ni à un OS : elle frappe toute lane qui poste un corps
de fichier via `-f`.

- #17270 — payload JSON complet publié comme body de PR (3903 caractères, le vrai corps échappé
  dans la valeur `body`) — siège po-2023:CoursIA-2 — corrigé par extraction + PATCH `--input`.
  Rouge `tag_required` en trompe-l'œil : il nommait une discipline absente, pas l'accident de
  transport (#17326).

## Déporté de .claude/rules/gh-posting-hygiene.md — amincissement #29600 (2026-11-30)

Passages retirés du fichier auto-chargé `.claude/rules/gh-posting-hygiene.md` (base `212c4a0ceef7`), recopiés verbatim avec leur numéro de ligne d'origine. Le fichier garde la prescription ; ce qui part ici, ce sont les récits, motifs, historiques datés et listes de détail.

### slim-29600-source-16866

Ligne(s) 3 d'origine, verbatim :

```text
S'applique à **toute lane qui poste un corps depuis un fichier** (commentaire d'issue/PR, review, edition de body) via `gh api` ou `gh pr comment`. Source : incident #16866 (3 occurrences mesurées, 2 sièges, 2 OS — Linux conteneur NanoClaw ET Windows po-2025).
```

### slim-29600-instance-17270

Ligne(s) 24 d'origine, verbatim :

```text
2. **Structure** (#17326) : le corps publié ne doit **pas parser en objet JSON portant une clé `body`** — c'est le payload JSON complet passé comme corps, le vrai corps échappé à l'intérieur d'une valeur de chaîne. Le corps publié est alors **long** (la garde de longueur est structurellement aveugle) et se présente comme un bloc JSON plausible. Instance mesurée : #17270 — le rouge `tag_required` accusait une discipline absente alors que le corps source de la lane était correct.
```

### slim-29600-incidents

Ligne(s) 56, 57, 58, 59 d'origine, verbatim :

```text
Quatre occurrences mesurées sur 3 sièges et 2 OS — la classe n'est ni spécifique à un siège ni à
un OS, elle frappe toute lane qui poste un corps de fichier via `-f`. Le récit détaillé (sièges,
chemins, remédiation, le trompe-l'œil du rouge `tag_required` sur #17270/#17326) :
[docs/reference/gh-posting-hygiene-detail.md](../../docs/reference/gh-posting-hygiene-detail.md).
```


### slim-29600-garde-tranche4b

Déporté de `.claude/rules/gh-posting-hygiene.md` — amincissement #29600, tranche 4b (2026-12-09). Les deux prédicats et leurs commandes, telles que la règle les portait :

```bash
gh api repos/jsboige/CoursIA/issues/comments/<id> --jq '.body | length'
# predicat structurel (membre 2) — PAYLOAD-TRAP si le corps entier est l'objet payload :
gh api repos/jsboige/CoursIA/issues/comments/<id> --jq .body | python -c "import json,sys
try:
    p = json.loads(sys.stdin.read()); trap = isinstance(p, dict) and isinstance(p.get('body'), str)
except Exception:
    trap = False
print('PAYLOAD-TRAP' if trap else 'OK')"
```

Périmètre exact de l'organe : le littéral `@<path>` (commentaires + bodies de PRs) et le payload-JSON-comme-corps (commentaires + bodies de PRs ouvertes — l'endpoint commentaires ne voit jamais un body de PR) ; verdict `TRAPPED` accompagné de la liste et de la commande PATCH, avec le corps extrait pour le membre 2.

## Déporté de .claude/rules/gh-posting-hygiene.md — amincissement #29600, tranche 5b (2026-12-15)

Passages retirés du fichier auto-chargé `.claude/rules/gh-posting-hygiene.md` (base `220608ed958`), recopiés verbatim avec leur numéro de ligne d'origine. Le fichier garde ses deux HARD, la table des formes sûres, la remédiation PATCH, les commandes de l'organe et ses verdicts ; ce qui part ici, ce sont les explications de mécanisme, les renvois et les listes de référence.

### slim-29600-regle-tranche5b

Ligne(s) 7 d'origine, verbatim :

```text
Le préfixe `@` n'est expansé **que par les champs typés `-F`**. Avec `-f` (chaîne brute), GitHub reçoit le texte littéral `@/tmp/f.md` — **échec 100 % silencieux** : 0 erreur, le commentaire atterrit avec un corps inutile de ~30-50 caractères.
```

Ligne(s) 24 d'origine, verbatim :

```text
2. **Structure** (#17326) : le corps publié ne doit **pas parser en objet JSON portant une clé `body`** — c'est le payload JSON complet passé comme corps, le vrai corps échappé à l'intérieur d'une valeur de chaîne. Le corps publié est alors **long** (la garde de longueur est structurellement aveugle) et se présente comme un bloc JSON plausible.
```

Ligne(s) 26 d'origine, verbatim :

```text
Commandes de contrôle (longueur, prédicat structurel) : [détail](../../docs/reference/gh-posting-hygiene-detail.md#slim-29600-garde-tranche4b) ; les deux prédicats sont aussi portés par `scripts/ci/check_gh_comment_traps.py` (section suivante).
```

Ligne(s) 43 d'origine, verbatim :

```text
L'organe couvre **les deux membres** de la famille — littéral `@<path>` et payload-JSON-comme-corps, commentaires et bodies de PRs. Verdicts : `TRAPPED` (exit 1, liste + commande PATCH) · `CLEAN` · `UNKNOWN` (réseau — jamais un rouge forge, #14849). Le critère d'escalade NanoClaw (« 3ᵉ occurrence ») se mesure avec cet organe. Périmètre exact et recoupements : [détail](../../docs/reference/gh-posting-hygiene-detail.md#slim-29600-garde-tranche4b).
```

Ligne(s) 45 d'origine, verbatim :

```text
## Incidents de référence
```

Ligne(s) 47 d'origine, verbatim :

```text
Quatre occurrences, 3 sièges, 2 OS — récit : [docs/reference/gh-posting-hygiene-detail.md](../../docs/reference/gh-posting-hygiene-detail.md).
```

Ligne(s) 53-54 d'origine, verbatim :

```text
- #16866 — issue fondatrice (mesure, sièges, parade)
- #17326 — second membre de la famille (payload JSON comme corps, angle mort structurel de la garde de longueur)
```
