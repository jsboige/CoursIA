# Posting gh — incidents de référence

> REFERENCE — vivante — dernière révision 2026-11-30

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
