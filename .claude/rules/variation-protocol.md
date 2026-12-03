# Protocole de variation — pointeur (corps chargé à la demande)

S'applique à **tous les workers** (`po-*`) **et au coordinateur `ai-01`**. Source : mandat user 2026-07-21.

**Le corps de cette règle vit dans le skill `/variation-protocol`** : [`.claude/skills/variation-protocol/SKILL.md`](../skills/variation-protocol/SKILL.md) — §1 le tag de grain (litmus TIER, énumération GENRE CLOSE, partition CONTENU/META, grains REPAIR), §2 les trois gates G-VAR-1/2/3, §3 le merge-gate coordinateur, §4 le provisionnement d'exception, §5 l'auto-détection.

**Charger `/variation-protocol` avant de rédiger un `[CLAIMED]` ou un body de PR** (le TIER s'y décide par son litmus, le GENRE y est pris dans l'énumération CLOSE), **et à chaque passe de merge du coordinateur** : ces prescriptions ne sont plus injectées automatiquement, elles sont sur demande.

**Le tag, en première ligne de tout `[CLAIMED]` et de tout body de PR** :

```
Grain: <TIER>/<GENRE> — lane <machine:workspace> — prev: <TIER>/<GENRE> #<PR>
```

**Les trois gates, titres seulement** (leurs conditions sont dans le skill) : **G-VAR-1** plat principal DEEP, dans un genre de CONTENU — une LIGHT, un MED ou un genre META ne tient jamais le plancher · **G-VAR-2** budget LIGHT proportionnel, par lane et par jour · **G-VAR-3** pas deux fois le même genre LIGHT consécutif.

  **Exemption de lane (#26988, décision user Q194 a du 16/11/2026)** : la lane désignée pour les organes de CI est **exempte de G-VAR-3** (liste unique : `G_VAR3_EXEMPT_LANES` dans l'organe) ; **G-VAR-1 et G-VAR-2 restent appliqués** ([détail §15](../../docs/reference/variation-protocol-detail.md)).

Détail, justifications mesurées, incidents et historique : [docs/reference/variation-protocol-detail.md](../../docs/reference/variation-protocol-detail.md).

Chargement à la demande : décision de harnais de la campagne d'amincissement #29600 (mandat user du 03/12 10:07Z). Le corps déplacé est identique, hormis le préfixe relatif de ses liens ; seule l'injection automatique cesse.
