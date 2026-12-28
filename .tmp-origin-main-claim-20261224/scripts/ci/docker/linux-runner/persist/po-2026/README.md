# `po-2026/` -- pool de runners `coursia-linux` sans Docker, et sans borne jusqu'au 2026-09-22

Ce sous-repertoire porte la chaine de runners self-hosted de **po-2026**. Elle est
la seule du parc a ne reposer **ni sur Docker, ni sur une unite systemd** : c'est
ce qui la rend invisible dans les documents qui decrivent le parc par ses
conteneurs et ses unites.

| Fichier | Chemin vivant | Etat |
|---|---|---|
| `pool.sh` | `/home/jesse/CoursIA-runners-p0/pool.sh` (WSL Ubuntu) | **deploye et vivant** -- superviseur du pool, 8 slots depuis le 2026-09-22. **Source deposee ici depuis le 2026-10-06** (avant, le depot ne portait que ce README) : copie byte-identique a la source `D:\Dev\CoursIA-runners-p0\pool.sh` et a la copie vivante WSL (`sha256:48bb6f272dd21aaf6ec3ec5b0fec659fbce07ff7608f7972dff5c73da7bbfab8`, 11197 octets, LF) -- le correctif `validate_keep` est verifiable depuis le depot ; **etat au 2026-11-25 : la copie vivante est la version de #19800, sans les deux livraisons posterieures du depot** (cf. « Mesure du 2026-11-25 » ci-dessous) |
| `run-pool-po2026.sh` | `C:\dev\CoursIA-runners-p0\run-pool-po2026.sh` (hote Windows) | **deploye et vivant** -- lanceur de la tache planifiee, porte la borne CPU/memoire. La premiere forme ecrite le 2026-09-22 ne relancait **rien** (cf. piege du transport ci-dessous) ; la forme livree est verifiee de bout en bout ; depuis le 2026-11-25, le lanceur attend aussi le gestionnaire systemd utilisateur (cf. « Le piege du logon » ci-dessous) |

## `validate_keep` -- la porte contre les `_work` endommages (#14801)

Deploye le 2026-09-28 23:13Z (fenetre accordee 22:06Z, zero job coupe). La classe
de defaut : un `_work` chaud transporte l'index menteur d'un checkout sparse
(bits `skip-worktree` sur des fichiers absents, `git status --porcelain` **vide**
-- l'arbre se declare sain) et le job suivant meurt sur `not uptodate; will not
remove`. `validate_keep()` (appelee par `restore_work()`) valide l'arbre parque
avant de le restaurer : bits `^S` OU `update-index --really-refresh` + statut
sale = **endommage** -> le keep est ecarte et le slot repart froid (seul etat de
confiance) ; un keep sain reste chaud (objectif #18225 preserve). Preuve au
deploiement : `pool.log` 01:13:13-14 locales, `slot1/slot2/slot3: _work ecarte
(endommage) -> slot froid` -- les trois keeps herites des forks v1 interceptes
des le premier spawn.

**Attention -- la chaine est coupee en deux repertoires.** Mesure du 2026-09-22 :

| Repertoire hote | Contenu |
|---|---|
| `C:\dev\CoursIA-runners-p0\` | **le lanceur seulement** (`run-pool-po2026.sh`) -- c'est le chemin fige dans l'action de la tache planifiee, donc celui qui ne peut pas bouger sans redeployer la tache |
| `D:\Dev\CoursIA-runners-p0\` | **le superviseur seulement** (`pool.sh`) |

Les deux ne sont **pas** une jonction l'un de l'autre : ce sont deux repertoires
distincts, aux contenus disjoints. Chercher `pool.sh` sous `C:\dev\...` ou
`run-pool-po2026.sh` sous `D:\Dev\...` rend un fichier absent -- ce qui, lu vite,
ressemble a « la source n'existe plus ». La copie vivante cote WSL
(`/home/jesse/CoursIA-runners-p0/pool.sh`) est une copie **LF** de la source `D:` ;
les deux ont ete mesurees **byte-identiques** le 2026-09-22 (`sha256:458b6bf3af69...`).

## Architecture mesuree (firsthand sur po-2026, 2026-09-22)

| Element | Valeur mesuree | Oracle |
|---|---|---|
| Distro | Ubuntu 24.04.3 LTS (noble) | `. /etc/os-release` |
| PID 1 de la distro | `systemd` 255 (255.4-1ubuntu8.17) | `ps -p 1 -o comm=` |
| Utilisateur | `jesse`, `$HOME=/home/jesse` | `id -un` |
| Daemon Docker | **absent** -- le binaire `/usr/bin/docker` est installe, `/var/run/docker.sock` n'existe pas | `ls /var/run/docker.sock` |
| Unite systemd du pool | **aucune** -- `systemctl --user list-units 'coursia*'` rend 0 unite | `systemctl --user list-units` |
| Declencheur hote | tache planifiee `CoursIA-LinuxRunners-po2026`, type **a l'ouverture de session**, compte `jsboi` | `schtasks /Query /TN ... /V /FO LIST` |
| Action de la tache | `C:\Program Files\Git\bin\bash.exe -l /c/dev/CoursIA-runners-p0/run-pool-po2026.sh` | idem |
| Labels demandes par un slot | `coursia-ephemeral,coursia-linux` | `pool.sh` |
| Nom d'un slot | `myia-po-2026-wsl-<n>` | `pool.sh` |
| Mode | `--ephemeral` + `run.sh --once` : un slot sert **un** job puis se desenregistre et est re-cree | `pool.sh` |

Le superviseur est un script bash qui boucle : pour chaque slot mort, il reminte un
registration token (`gh.exe api .../registration-token`), extrait le bundle runner
dans `slot-<n>/`, enregistre le runner en ephemeres et lance `run.sh --once`. Un
`flock -n` sur `pool.lock` garantit qu'il n'y en a qu'un.

L'hote est declare depuis le 2026-11-25 dans `scripts/ci/declared_runner_hosts.json`
(#22937). Un passage de `scripts/ci/check_runner_starvation.py` rend alors
`POOL ABSENT` quand plus aucun runner `myia-po-2026-wsl-*` n'est inscrit. La perte
avec des runners encore inscrits hors ligne est rendue `POOL LOSS` pour tout hote,
sans declaration. Un changement de taille du pool doit reporter `slots` dans ce fichier.

**Cette architecture n'est pas un choix documente, c'est un etat de fait** : aucun
des fichiers de `persist/` ne decrit po-2026, et aucun document du depot ne
mentionnait que cette machine servait des jobs `coursia-linux`.

## Le defaut livre par la PR du 2026-09-22 : le pool n'etait borne par RIEN

Mesure avant le correctif, sur le superviseur vivant :

```
$ cat /proc/<superviseur>/cgroup
0::/init.scope
```

`/init.scope` est le scope de l'init WSL. Le pool n'etait donc borne ni par une
unite, ni par un scope, ni par un conteneur -- **aucun des quatre leviers** que le
`README.md` parent decrit pour le parc dockerise (`coursia-ci.slice`, la limite par
conteneur, `COURSIA_RUNNER_CPU_BUDGET`, `COURSIA_RUNNER_BUDGET_GB`) n'existe ici :
les trois derniers supposent un daemon Docker, et le premier une unite.

Consequence concrete : avec `POOL_SIZE=8`, huit jobs simultanes pouvaient prendre
les 20 vCPU et la memoire de la VM, famine de la lane interactive incluse. Le
`README.md` parent documente deja ce que coute un cap mal dimensionne (correction 5 :
un cap juge « ~10x le pic mesure » a fait OOM un rendu Quarto) -- ici il n'y avait
pas de cap du tout.

## La borne livree, et pourquoi ce mecanisme

Le mecanisme disponible dans cette distro est un **scope systemd utilisateur** :

```bash
systemd-run --user --scope --unit=coursia-pool-po2026 \
  -p CPUQuota=1400% -p MemoryMax=20G "$HOME/CoursIA-runners-p0/pool.sh"
```

C'est ce que fait `run-pool-po2026.sh`. Trois raisons, chacune mesuree :

1. **Les controleurs n'existent pas a la racine du cgroup v2.** `cat
   /sys/fs/cgroup/cgroup.controllers` rend `cpuset cpu io memory hugetlb pids rdma` :
   la liste est vide de tout fichier de limite a ce niveau, donc ecrire
   `memory.max` a la racine n'est pas un chemin disponible.
2. **systemd tourne en PID 1 dans la distro** (255), donc `systemd-run --user`
   dispose d'un gestionnaire pour creer et borner le scope. Le scope est nomme,
   donc verifiable : `systemctl --user status coursia-pool-po2026.scope`.
3. **Le mecanisme est verifiable par le cgroup du processus.** Mesures du
   2026-09-22 : superviseur nu `0::/init.scope` ; processus dans un scope utilisateur
   nomme `0::/user.slice/user-1000.slice/user@1000.service/app.slice/<nom>.scope`.
   C'est le tell du defaut, et il ne demande aucune hypothese sur la facon dont le
   processus a ete lance.

### Le piege du transport `wsl.exe` -- un `$` dans la commande, et la borne disparait

Premiere ecriture du lanceur, le 2026-09-22 : le script construisait la commande
avec des variables.

```bash
# NE PAS FAIRE -- cette forme ne borne rien et ne relance rien
exec wsl.exe -d Ubuntu -- bash -lc '
set -u
UNIT=coursia-pool-po2026
exec systemd-run --user --scope --unit="$UNIT" -p CPUQuota=1400% -p MemoryMax=20G \
  "$HOME/CoursIA-runners-p0/pool.sh"
'
```

Mesure : la tache planifiee rendait

```
Failed to mangle scope name: Invalid argument
```

`UNIT` etait arrive **vide** cote WSL : Git Bash (MSYS) mange les references `$VAR`
avant que WSL ne les voie. La commande devenait donc `--unit=` (unite sans nom) et
un chemin d'executable vide. Le tell est trompeur -- le message parle de « mangle »,
pas de variable perdue, et rien n'indique que c'est le transport qui a mange le
texte.

Le meme piege frappe **le transport, pas le contenu** : une commande mono-ligne
`wsl.exe -d Ubuntu -- bash -lc 'UNIT=x; echo "[$UNIT]"'` rend `[]` exactement comme
la forme multi-lignes. Ce qui marche est une commande **sans aucun `$`**, chemins
ecrits en clair :

```bash
exec wsl.exe -d Ubuntu -- bash -lc 'systemd-run --user --scope --unit=coursia-pool-po2026 -p CPUQuota=1400% -p MemoryMax=20G /home/jesse/CoursIA-runners-p0/pool.sh'
```

(une seule ligne -- la forme exacte du fichier livre, sans `$` ni continuation de ligne)

**Ce que ca a coute, et pourquoi c'est ecrit ici.** Le defaut n'etait pas seulement
que le pool restait sans borne : la tache planifiee **ne relancait plus le pool du
tout**. Un redemarrage de la machine aurait laisse po-2026 avec **zero** slot
`coursia-linux`, et le message d'erreur n'aurait accuse ni la variable ni le
transport. La verification qui l'attrape est de bout en bout : lancer le script par
son chemin de production et verifier qu'une ligne **du jour** apparait dans
`/home/jesse/CoursIA-runners-p0/pool.log` -- un `systemd-run` qui rend « Running as
unit: ... » ne prouve pas que le superviseur a ete atteint.

### Le piege du logon -- attente du gestionnaire utilisateur (mesure 2026-11-25)

Le declencheur de la tache planifiee est **l'ouverture de session**. Le 25/11, elle a
echoue peu apres le boot et le pool n'a pas redemarre automatiquement. Une course au
demarrage du gestionnaire systemd utilisateur est plausible, mais sa cause exacte
n'a pas ete observee.

Mesure du 25/11, a la premiere ouverture de session apres un redemarrage de po-2026 :

| Fait | Oracle |
|---|---|
| Demarrage Windows a 12:44:52 (heure locale) | `LastBootUpTime` |
| Tache lancee a 12:45:23 (heure locale), code de sortie 1 | `Get-ScheduledTaskInfo` |
| Demarrage du noyau de la distro vers 12:45:48 | deduit des horodatages systemd, estimation |
| Premiere entree visible du journal utilisateur a 12:46:47 | `journalctl --list-boots`, journal systeme non lisible avec ce compte |
| Aucune ligne dans `pool.log` pour ce lancement | le superviseur n'a jamais ete atteint |
| 8 runners `myia-po-2026-wsl-*` hors ligne pendant environ 1 h 45 | inventaire GitHub ; relance a la main, `pool demarre` a 14:29:19 |

La tache a precede de 84 s la premiere entree relevee dans le journal utilisateur.
Cette chronologie ne prouve pas a elle seule que le gestionnaire etait absent ni la
cause de l'echec. La sortie standard de la tache n'a pas ete conservee ; le code de
sortie seul ne permet pas de trancher.

Le lanceur attend donc desormais que le gestionnaire reponde a une sonde : au plus
60 essais et 59 pauses de 5 s, en plus du temps des appels, puis un echec
(`exit 1`, message sur stderr) :

```bash
until wsl.exe -d Ubuntu -- bash -lc 'systemctl --user show --property=Version --no-pager --value' >/dev/null 2>&1; do
  ... sleep 5 ...
done
```

Trois contraintes de forme, chacune heritee d'un piege deja paye sur ce lanceur :

- la chaine passee a `wsl.exe` reste un **litteral sans `$`** (piege du transport ci-dessus) ;
- la boucle et ses variables vivent dans **ce fichier**, evaluees par le bash qui lit le
  script, jamais dans la chaine transportee par `wsl.exe` ;
- la borne est explicite : une attente sans fin masquerait une VM qui ne demarre pas.

Banc : `test_run_pool_logon.sh` (13 verdicts, cote hote sous Git Bash) : les
scenarios du gestionnaire, leurs controles negatifs, puis le temoin de garde.
Si `wsl.exe` ou `sleep` ne se resout pas au stub attendu, le banc s'arrete avant
le premier scenario : sans son stub, un scenario peut appeler le vrai WSL ou
attendre pour de vrai. Le temoin de garde rejoue une copie du banc, un stub
absent a la fois : elle s'arrete sans lancer de scenario, et la meme copie sans
la garde en lance un. Ces copies ne peuvent pas atteindre le vrai WSL. Controle
negatif mesure : le meme banc sur un lanceur dont la pause vaut 2 s, puis dont
le message d'echec est retire, rend chacun **12 PASS / 1 FAIL**.

**Etat de la preuve, a lire tel quel.** Verifie le 25/11 : la sonde exercee sur un
gestionnaire vivant (elle rend `255.4-1ubuntu8.18`) et `bash -n` sur le script.
Le banc rend 13 PASS / 0 FAIL, rejoue le 26/11 avec le temoin de garde. Il execute le
lanceur avec des stubs : il ne dit rien du comportement **au boot**. Le lanceur du
depot reprend la logique de la copie vivante ; seuls leurs commentaires different,
pour distinguer les faits observes de l'hypothese. Non observe : le comportement au
boot depuis le correctif. Sa preuve
est la premiere ouverture de session apres le prochain redemarrage -- une ligne
`pool demarre` du jour dans `pool.log`, sans geste manuel.

### Dimensionnement -- mesure sur cette machine, pas recopie

| Ressource | Mesure po-2026 | Borne posee | Motif |
|---|---|---|---|
| vCPU | `nproc` = 20 (i7-12700H) | `CPUQuota=1400%` = 14 vCPU | 14 pour la CI, 6 laisses a l'interactif |
| Memoire VM | `free -g` : 23 Go vus par WSL | `MemoryMax=20G` | backstop contre la famine de la lane interactive ; le plafond dur reste la memoire de la VM |
| Swap | 32 Go | non borne | hors perimetre de cette PR |

**Le cap annonce a d'abord ete 16 Go, il est livre a 20 Go** -- et l'ecart est
assume, pas silencieux : le pic de la phase de test est **non mesure** sur cette
machine, et le `README.md` parent documente qu'un cap serre sur une extrapolation a
deja produit un OOM reel. Poser 16 Go sur une VM de 23 Go n'aurait rien protege de
plus qu'un plafond a 20 Go, tout en augmentant le risque de tuer un job legitime.

La borne est **au niveau du pool, pas du slot** : c'est une propriete a connaitre,
car elle ne protege pas un slot isole mais l'ensemble `pool + hote`. Un seul job
pathologique peut consommer la part des huit.

## Le piege du verrou -- `kill` du superviseur ne libere pas le pool

Mesure firsthand : apres `kill -TERM <superviseur>`, la relance immediate rend

```
2026-09-22T11:55:00+02:00 pool deja actif (/home/jesse/CoursIA-runners-p0/pool.lock)
```

Le `flock` est pose sur le descripteur 9 avant la boucle, et **les sous-shells de
slot l'heritent**. Tuer le seul superviseur laisse donc le verrou tenu par le slot
encore vivant, et toute relance echoue proprement mais sans effet.

Ce que ca implique pour une procedure de redemarrage :

- **ne pas boucler sur `kill` puis relance** en esperant que ca converge : la
  relance echoue tant que le dernier slot n'a pas termine son job ;
- **attendre la liberation du verrou** en la sondant
  (`flock -n "$HOME/CoursIA-runners-p0/pool.lock" -c true`), puis relancer ;
- **ne pas tuer les slots** pour aller plus vite quand un job est en vol : c'est
  couper un job CI reel. Tuer le superviseur seul est sur -- les slots lui
  survivent et terminent leur job.

## Ce que le pool doit fournir -- le contrat de l'image, pas la liste des pannes observees

Le PATH du **process runner** (lu dans `/proc/<pid>/environ`, pas deduit d'un shell) commence par
`/home/jesse/.cargo/bin:/home/jesse/.elan/bin:/home/jesse/.local/bin:...` : `~/.local/bin` est donc
visible des jobs. C'est ce repertoire qui doit porter les binaires que les workflows appellent en
**nom nu** -- et c'est ce qui rend la panne discrete : un binaire absent ne casse pas le runner, il
fait echouer **les jobs d'une seule famille**, en accusant leur contenu.

| Binaire | Pourquoi il est requis | Symptome quand il manque | Etat au 2026-10-08 |
|---|---|---|---|
| `gh` | gardes de perimetre et suites de tests lisent `gh pr view --json files` | `FileNotFoundError: 'gh'`, `check_exit: 127` -> `BASELINE_FAILED` ; le garde de perimetre sort en fail-loud **sans citer de contradiction reelle** | installe dans `~/.local/bin` (2.99.0, aligne sur l'epingle image le 2026-10-08, SHA-256 du Dockerfile verifiee — cf. divergence corrigee ci-dessous) |
| `python` | des workflows appellent `python script.py` en nom nu ; Ubuntu ne fournit que `python3` | `line 1: python: command not found`, `exit 127` (rendu Quarto : `python scripts/ci/regen_quarto_render.py`) | lien `~/.local/bin/python -> /usr/bin/python3` (3.12.3) |

**Le piege de la sonde, mesure le 2026-09-22.** `command -v python` depuis un shell WSL ordinaire rend
**ABSENT avant comme apres** la pose du lien -- parce que ce shell n'a pas `~/.local/bin` dans son PATH.
La sonde qui compte est celle qui **adopte le PATH du runner** :

```bash
PID=$(pgrep -f "Runner.Listener" | head -1)
export PATH=$(tr '\0' '\n' < /proc/$PID/environ | sed -n 's/^PATH=//p')
command -v python   # -> /home/jesse/.local/bin/python
command -v gh       # -> /home/jesse/.local/bin/gh
```

Sonder avec son propre PATH conclut a tort que le correctif n'a pas pris : les deux PATH different, et
seul celui du runner decide de ce que les jobs voient.

**Consequence a connaitre de toutes les lanes.** Tant qu'un de ces deux binaires manque, un rouge sur
les checks concernes **ne dit rien du contenu de la PR** -- il atteste un binaire absent. Inversement :
ne pas "reparer" un body ni skipper un test en reponse a ce rouge. Ce pool sert des runners
`coursia-linux` **partages** : la panne produit des faux rouges pour **toutes** les lanes qui y tournent,
pas seulement pour celle de cette machine.

**Un rebuild du pool perd ces deux binaires.** Ils ne sont ni dans le depot ni dans un paquet systeme :
la reconstruction du 21/09 (apres la purge `C:\dev` du 17/09) a reproduit `pool.sh` et le lanceur, mais
pas les binaires -- c'est exactement ainsi que les deux pannes sont nees. Toute reconstruction doit
rejouer les deux commandes de pose.

### Le contrat se lit dans le Dockerfile, et la table ci-dessus etait pilotee par les symptomes

Les deux lignes precedentes ont ete ecrites **apres** deux pannes observees. C'est une methode qui
**retarde structurellement** : un item du contrat qui n'a pas encore mordu n'y figure pas, donc le
prochain defaut est necessairement une decouverte. Le contrat reel est celui que l'image
`scripts/ci/docker/linux-runner/Dockerfile` pose, avec sa rationale -- la source, pas la trace.

Mesure du **2026-09-22** sur les slots natifs (`myia-po-2026-wsl-1/-2`, hors image), item par item,
depuis le PATH du process runner :

| Item du contrat d'image | Source | Etat mesure sur les slots natifs | Symptome s'il manque |
|---|---|---|---|
| `python` (nom nu) | Dockerfile l.23-26 `python-is-python3` | **present** -- `~/.local/bin/python -> /usr/bin/python3` (3.12.3) | `python: command not found`, exit 127 |
| `gh` | Dockerfile l.70-78, epingle `2.99.0` + SHA-256 | **present, 2.99.0** (aligne le 2026-10-08 sur l'epingle image, cf. divergence corrigee ci-dessous) | `FileNotFoundError: 'gh'`, `check_exit: 127`, gardes qui sortent **sans poster** |
| `lsb_release` | Dockerfile l.30-33, pour `setup-python` + `cache: pip` | **present** | `Unable to locate executable file: lsb_release` |
| `zstd` | Dockerfile l.34-35, pour `actions/cache` / `upload-artifact` | **present** | repli gzip (fonctionne, plus lent) -- non bloquant |
| `python3-yaml` | Dockerfile l.36-38 | **present** (`yaml 6.0.1`) | `import yaml` echoue, puis le `pip install` de repli echoue aussi |
| **`PIP_BREAK_SYSTEM_PACKAGES=1`** | Dockerfile l.14-21 + `ENV` l.40 | **ABSENT -- lacune reelle** | le `pip install` de repli est **refuse** par PEP 668, et le workflow meurt sur son propre repli |

**La sixieme ligne est la lecon de la section.** Les cinq premieres sont des **binaires**, et une table
de binaires ne peut pas attraper la sixieme : c'est une **variable d'environnement**. Le contrat de
l'image n'est donc pas "des outils dans le PATH", c'est "l'environnement que les workflows supposent".

Mesure de la lacune, firsthand, sur l'hote (2026-09-22) :

```bash
printf '%s\n' "${PIP_BREAK_SYSTEM_PACKAGES:-<non posee>}"   # -> <non posee>
ls /usr/lib/python3*/EXTERNALLY-MANAGED                      # -> /usr/lib/python3.12/EXTERNALLY-MANAGED
python3 -m pip install --dry-run pyyaml                      # -> refuse : "See PEP 668"
```

L'image documente le cas exact, verbatim (Dockerfile l.14-21) : « Debian marque son Python systeme
`externally-managed`, donc `pip install <x>` est REFUSE la ou il passe sur ubuntu-latest -- un workflow
qui fait `import yaml || pip install pyyaml` meurt sur le pip (run 33651913220, Unique Check-Run Names
Guard). » Un slot natif ne peut pas heriter d'un `ENV` d'image : **le pool doit le poser lui-meme**.
C'est fait dans `pool.sh` (`export PIP_BREAK_SYSTEM_PACKAGES=1`, avant la boucle de spawn), donc la
variable est heritee par `run.sh` -> `Runner.Worker` -> les etapes du job, par le meme canal que le
PATH (mesure : le PATH de `pool.sh` est bien retrouve dans `/proc/<pid>/environ` des listeners).

**Divergence de version sur `gh` : corrigee le 2026-10-08.** L'image epingle `2.99.0` + SHA-256
(Dockerfile l.73-74) ; le slot natif a porte `2.90.0` du 2026-09-22 (pose manuel, mtime 09:40:45Z)
au 2026-10-08 00:18. Correction, avec la discipline du Dockerfile : release Linux officielle
`gh_2.99.0_linux_amd64.tar.gz`, SHA-256 verifiee contre le pin (`ed4960225d2833e04a61590d9fa2b5773d147f3aa375459e5466a40c102f3832`), posee par `mv` atomique dans `~/.local/bin/gh` -- les
`Runner.Worker` vivants ont `~/.local/bin` en tete de PATH (mesure `/proc/<pid>/environ`), leurs execs
de `gh` ulterieurs resolvent 2.99.0 sans redemarrage du pool. La lecon qu'il faut garder : l'ecart
etait **invisible** tant que la sonde se contente de `command -v gh` -- "present" n'est pas "conforme".
Le gate `ensure_host_contract` de `pool.sh` crie desormais sur toute divergence de version.

**Ce qui reste sans temoin apres cette PR.** Les deux binaires sont presents sur l'hote mais poses **a la
main**, et aucun run n'a atterri sur `myia-po-2026-wsl-*` depuis leur pose : les runs verts de
`quarto-pages-deploy` posterieurs (11:18Z, 11:17Z, 11:03Z) ont tous ete pris par `myia-ai-01-wsl-*`,
donc ils **ne prouvent rien** sur ce parc. L'etat honnete est "reparable et mesure conforme, pas
observe conforme".

## Le tool-cache est detruit a chaque respawn -- et ce que cela coute aux autres lanes

Meme classe que la section precedente (le pool ne fournit pas ce que les jobs attendent, et le rouge
accuse ensuite le contenu d'une PR), mais **un cran plus bas** : ce n'est pas un binaire en nom nu, c'est
l'**interpreteur lui-meme**, qui est re-telecharge a chaque job.

Mesure firsthand le 2026-09-22 :

| Fait | Preuve |
|---|---|
| Le repertoire du slot est **efface** a chaque respawn | `pool.sh` : `rm -rf "$dir"; mkdir -p "$dir"` avant `config.sh` |
| Aucun cache partage n'est declare | `grep -c RUNNER_TOOL_CACHE pool.sh` -> **0** |
| Le pool respawn beaucoup | `pool.log` -> **383** `spawn slot` |
| Aucun stamp de completude | aucun `_work/_tool/Python/*/x64.complete` (les slots sont vides entre deux jobs) |
| `setup-python` **re-telecharge** donc l'interpreteur a chaque job | log de job : `Version 3.12 was not found in the local cache` -> `Download from .../python-3.12.14-linux-24.04-x64.tar.gz` |

Deux consequences mesurees, et deux corrections de nature differente :

1. **L'interpreteur frais est nu.** Un job qui lance `python -m pytest` **sans installer pytest** depend
   donc d'un prerequis non declare : il passe ou rougit **selon le slot qui le prend**, pas selon la PR.
   Mesure : le **meme** workflow conclut `success` sur `myia-ai-01-wsl-1` pour une branche et
   `No module named pytest` (`exit 1`) sur `myia-po-2026-wsl-5` pour une autre ; et le **meme** slot
   rougit une branche d'une **autre lane** (`feature/math-delims-detector`). Cinq workflows etaient dans
   ce cas (les quatre ratchets + `translation-hot-drift-advisory`) : corriges **cote depot** en
   declarant la dependance (`python -m pip install --quiet pytest`, PR #17414) -- c'est l'option (b)
   ci-dessous, et elle est preferable a l'option (a) tant qu'on ne veut pas toucher un pool en service.

2. **Mismatch d'interpreteur.** L'etape d'install du golden-set reussit et l'execution Papermill echoue
   quand meme : `Requirement already satisfied: numpy==2.4.4 in /home/jesse/.local/lib/python3.12/site-packages`
   puis `ModuleNotFoundError: No module named 'numpy'`. Le notebook en echec etait un **GameTheory**,
   sans aucun rapport avec le diff de la PR qui le portait. pip installe dans un interpreteur, le kernel
   en execute un autre -- defaut **ouvert**, non tranche ici.

**Un troisieme cas, meme signature, cause encore differente** : l'env minimal de
`guard_gauntlet.run_check` gardait `PATH` mais omettait `LD_LIBRARY_PATH`. Le *loader* s'execute avant la
premiere instruction du check : sur un interpreteur du tool-cache (sans rpath), le check ne demarrait pas
-> `exit 127`, stdout vide -> `BASELINE_FAILED`, **indiscernable** de « le garde n'a rien detecte ».
Corrige en PR #17415 (8 echecs de `scripts/tests/test_guard_gauntlet.py` sur les slots po-2026, verts
ailleurs).

**Consequence de diagnostic, et c'est le point a retenir** : `BASELINE_FAILED` avec `check_exit: 127` a
desormais **trois** causes documentees -- binaire en nom nu absent (tableau ci-dessus), variable du loader
retiree par un env minimal, et crash de l'interpreteur sur chemin introuvable. Un `127` n'oriente donc
vers aucune des trois a lui seul ; la sonde qui discrimine est celle de la section precedente (adopter
le PATH du runner) completee par le `stderr` du check, jamais le seul code de sortie.

**Option (a), non appliquee et volontairement non appliquee** : partager le tool-cache entre respawns
(`export RUNNER_TOOL_CACHE="$BASE/toolcache"`, hors du repertoire efface) rendrait le cache hit
permanent, supprimerait le re-telechargement par job et rendrait le provisionnement a2 utilisable. Elle
n'est **pas** posee ici parce qu'elle exige un **redemarrage du pool**, qui tue les jobs en vol des autres
lanes : c'est un effet de bord a annoncer, pas un changement a glisser dans une PR de documentation.

## Sequence de deploiement

```bash
# 1. installer le lanceur a SON chemin vivant -- C:, pas D: : c'est le chemin
#    fige dans l'action de la tache planifiee :
install -m 0755 run-pool-po2026.sh /c/dev/CoursIA-runners-p0/run-pool-po2026.sh

# 2. cote WSL, le superviseur (copie LF, PAS de CRLF) -- chemin litteral, sans $ :
wsl.exe -d Ubuntu -- bash -lc 'install -m 0755 /mnt/d/Dev/CoursIA-runners-p0/pool.sh /home/jesse/CoursIA-runners-p0/pool.sh'

# 2b. les DEUX binaires que les jobs appellent en nom nu -- sans eux, des faux rouges
#     pour TOUTES les lanes (cf. section precedente). Aucun sudo requis :
wsl.exe -d Ubuntu -- bash -lc 'ln -sf /usr/bin/python3 /home/jesse/.local/bin/python'
wsl.exe -d Ubuntu -- bash -lc 'test -x /home/jesse/.local/bin/gh || echo "gh MANQUANT : poser la release Linux officielle dans ~/.local/bin"'
wsl.exe -d Ubuntu -- bash -lc '[ "$(/home/jesse/.local/bin/gh --version | head -1 | awk "{print \$3}")" = "2.99.0" ] || echo "gh NON CONFORME : aligner sur le pin Dockerfile l.73-74 (2.99.0)"'

# 3. relancer par le chemin de production (la tache planifiee) :
schtasks /Run /TN "CoursIA-LinuxRunners-po2026"

# 4. PREUVE que la relance a atteint le superviseur -- une ligne DU JOUR :
wsl.exe -d Ubuntu -- bash -lc 'grep -a "pool demarre" /home/jesse/CoursIA-runners-p0/pool.log | tail -2'

# 5. PREUVE de la borne -- le cgroup du superviseur (PID pris a l'etape 4) :
wsl.exe -d Ubuntu -- bash -lc 'pgrep -af "^bash /home/jesse/CoursIA-runners-p0/pool.sh"'
wsl.exe -d Ubuntu -- bash -lc 'cat /proc/<PID>/cgroup'

# 6. verifier le nombre de slots en ligne :
gh api repos/jsboige/CoursIA/actions/runners --paginate \
  --jq '.runners[] | select(.name|test("myia-po-2026-wsl-")) | .name'
```

Les etapes 4 et 5 sont les deux oracles. `systemd-run` qui rend « Running as unit »
ne prouve **pas** que le superviseur a ete atteint -- il l'a rendu pendant des
heures alors que `pool.sh` n'etait jamais lance (cf. le piege du transport
ci-dessus). La preuve de la **relance** est une ligne du jour dans `pool.log` ; la
preuve de la **borne** est le cgroup du processus. La liste des unites n'est qu'un
indice : elle rendait 0 unite sur le superviseur nu, et elle rend le scope nomme
seulement tant qu'il est vivant -- deux etats tres differents que la meme sortie
vide confond.

## Ce que cette PR ne tranche pas

- **`#14329` propose de supprimer le superviseur hote plutot que de le blinder**
  (runner non-ephemere en conteneur `--restart unless-stopped`). La borne livree ici
  est de la seconde famille : elle reduit le dommage, elle ne supprime pas le
  maillon. La position de `#14329` reste ouverte, et sur po-2026 elle supposerait
  d'installer un daemon Docker, absent aujourd'hui.
- **`#16646` demande de trancher la conteneurisation du superviseur ou de la refuser
  par ecrit.** Le scope livre ici est une troisieme voie (borner sans conteneuriser) ;
  il apporte une piece au dossier, il ne repond pas a l'issue.
- **Le cap de 20 Go est un backstop, pas un dimensionnement mesure** -- mais il a
  desormais un **premier echantillon**, et il faut le lire correctement.

  Mesure dans l'heure qui suit la montee a 8 slots, **6 jobs concurrents** :

  | Grandeur du scope | Valeur |
  |---|---|
  | `MemoryCurrent` | 16,6 Gio |
  | `MemoryPeak` | **18,98 Gio** (cap 20 Gio) |
  | `anon` | **0,73 Gio** |
  | `file` (dont `inactive_file` 14,13) | 15,18 Gio |
  | `memory.events` | `max 0`, `oom 0`, `oom_kill 0` |

  **Le piege de lecture, et il faut le dire parce qu'il est tentant :** un
  `MemoryPeak` a 18,98 Gio pour un cap a 20 Gio se lit « la borne est saturee ».
  C'est faux. L'essentiel est du **cache de pages** (`file`, dont 14,13 Gio
  inactifs donc reclamables) ; la memoire reellement demandee par les jobs est
  `anon` = **0,73 Gio**, soit ~120 Mo par job. Et `memory.events` rend
  `max 0 / oom 0 / oom_kill 0` : **le cap n'a jamais mordu**. La proximite
  apparente mesure la generosite du cache, pas une pression.

  Ce que ca dit du dimensionnement -- et ce que ca ne dit pas : un pool de
  8 jobs tient dans une empreinte anonyme de l'ordre du gigaoctet, ce qui laisse
  penser que 16 Go auraient suffi ; mais cet echantillon porte sur la phase de
  checkout/test et **un** pic, pas sur le job le plus lourd du depot (le rendu
  Quarto que le README parent documente comme fauteur d'OOM n'a pas ete rejoue
  ici). Le cap reste donc un backstop choisi haut, pas une mesure -- et la
  lecture correcte d'un `MemoryPeak` passe par `memory.stat`, jamais par le
  rapport peak/cap seul.

## Derive depot <-> vivant, mesuree le 2026-10-07

Le tableau ci-dessus annonce une copie `pool.sh` **byte-identique** a la source `D:`
(mesure du 2026-09-22). Cette annonce etait **fausse depuis le 2026-09-28** : la copie
du depot etait restee a la PR de livraison #17406 pendant que trois correctifs
etaient deployes en WSL sans redescendre au depot -- l'empreinte fait foi :

| Copie | md5 |
|---|---|
| `origin/main`, avant resynchronisation | `603748e03148e271671b50cf71d17b7a` |
| source `D:` **et** copie vivante WSL (mesure du 2026-10-07, correctif mint deploye) | `77e55f7df2ce82df7175064a0b31f43b` |
| tete de la PR maillon 3 (`test_pool_alternates.sh` vert dessus) — a rejoindre par `D:` et WSL au deploiement | `7df6190a16a06f3b968ae731e3a764fc` |

La copie du depot n'avait ni la garde anti-stall HTTPS (#18225), ni le workspace chaud
par slot (#18225 : 5,49 Gio de fetch complet evite a chaque job froid), ni la
quarantaine `validate_keep` (#14801). **Restaurer le pool depuis le depot
reintroduisait donc les deux defauts** que ces correctifs reparent. `run-pool-po2026.sh`
n'avait pas derive, lui -- byte-identique des deux cotes (`a14db6d6881d417dfb8eef309c639cd9`).

### Mesure du 2026-11-25 : la copie vivante est la version de #19800

Releve le 25/11 sur les trois copies de `pool.sh`, au retour de la machine :

| Copie | md5 | Octets | Lignes | Version |
|---|---|---|---|---|
| `origin/main` | `6e53dd6e376cd3e0a92dfee32714a830` | 20977 | 365 | #19664 (lecture de `pool-size.conf`) |
| source `D:` **et** copie vivante WSL (identiques entre elles) | `a5df12cb60a9c5ee072dd5c8d8533e61` | 15551 | 260 | #19800 (posee le 2026-10-08 a 00:37, heure locale) |

La copie vivante est **byte-identique a la version du depot au commit de #19800** :
elle n'a rien que le depot n'ait. Elle ne contient pas les deux livraisons
posterieures -- #19657 (magasin d'objets partage : `mirror_refresh`,
`ensure_alternates`, `seed_work`) et #19664 (lecture de `pool-size.conf`).

**Chronologie observee dans `pool.log`.** Le 2026-10-07 a 18:00:38, un demarrage
indiquait `POOL_SIZE=3, source=pool-size.conf`. La copie actuellement vivante, dont
l'empreinte correspond a #19800, ne contient pas ce lecteur. Au demarrage du
2026-10-09 a 09:50:43, le journal indique `POOL_SIZE=8`, comme aux demarrages suivants
releves jusqu'au 25/11. Ces observations ne prouvent pas la sequence exacte des copies.

Deux consequences, a lire avant tout depot de `pool.sh` sur cette machine :

- le fichier `pool-size.conf` (valeur `3`) est **inerte** sur la copie vivante ; la
  version du depot peut le lire au demarrage ;
- poser la copie du depot n'est donc **pas** un geste anodin : selon les variables
  d'environnement au demarrage, la taille pourrait passer de 8 a 3 slots.

Aucun depot n'est fait ici. La taille du pool est un arbitrage, pas une reparation.

## Le mint de token ne distinguait pas le transitoire du structurel

`mint_token` etait mono-coup : un seul appel a `gh.exe`, et un echec rendait le slot au
tick suivant du superviseur (30 s). Mesure du 2026-10-07 sur `pool.log` (**310 echecs**
depuis le 28/09, repartis sur les huit slots) :

| Cause | Occurrences | Nature |
|---|---:|---|
| `UtilAcceptVsock:271: accept4 failed 110` -- ETIMEDOUT de l'interop WSL -> `gh.exe` | **305** | transitoire |
| reponses tronquees (`unexpected EOF`, `unexpected end of JSON input`), crash de `gh.exe` | 5 | transitoire |

**Aucune n'etait structurelle.** La distribution n'est pas un goutte-a-goutte : **247 des
310** tiennent dans la seule fenetre `2026-10-05 23h -> 2026-10-06 02h`, ou le
superviseur re-tentait toutes les 30 s sans jamais nommer la cause. Le compte se fait par
proximite de lignes, pas par horodatage : la ligne `UtilAcceptVsock` **ne porte pas
d'horodatage**, un filtre par date la rend invisible et fait conclure a tort a une autre
cause.

Le superviseur **Docker** avait recu cette doctrine par #15154 (#16086 pour la
classification 4xx-terminal / 5xx-transitoire, #19597 pour le compte nomme) ; le pool
**natif** ne l'avait jamais recue. `mint_token` retente desormais les causes
transitoires (plafond `MINT_ATTEMPTS`, defaut 4, backoff 2/4/6 s), abandonne
immediatement sur un structurel (`HTTP 40[134]`, `Bad credentials`), et **nomme la
cause** dans `pool.log`.

Banc : `test_pool_mint.sh` (huit cas, via `POOL_PROBE=mint-token`, sans effet de bord).
Controle negatif mesure : le meme banc, retry neutralise, rend **4 PASS / 4 FAIL**.

## Persistance du confinement POOL_SIZE (Q17, 2026-10-07)

Un `POOL_SIZE` exporte par une session (le confinement 3 decide le 28/09) meurt
au premier redemarrage du parc — 4 redemarrages dans la nuit 06-07/10 l'ont
demontre (retour a 8 slots a 01:41 sans le confinement). `pool.sh` lit des
maintenant `$BASE/pool-size.conf` (un chiffre 1-8) quand l'env n'impose rien :
le fichier survit aux redemarrages, l'env explicite garde la priorite, toute
valeur hors bornes est ecartee au profit du defaut 8 (le scope `MemoryMax=20G`
a ete dimensionne pour 8 slots). Pose du confinement durable :

```bash
wsl.exe -d Ubuntu -- bash -lc 'echo 3 > /home/jesse/CoursIA-runners-p0/pool-size.conf'
```

Banc : `test_pool_size_conf.sh` (huit cas -- conf vs env vs defaut, valeurs
pourries et hors bornes, fichier sans newline final).

**Etat de deploiement au 2026-11-25 : cette lecture n'est pas sur la copie vivante** --
le pool demarre a 8 slots. Lire « Mesure du 2026-11-25 » dans la section « Derive depot
<-> vivant » avant tout depot de `pool.sh`.

## Le magasin d'objets partage -- maillon 3 de #18225 (2026-10-07)

Les deux premiers correctifs (#18225 : workspace persistant, quarantaine
`validate_keep`) rendaient le slot **chaud** le chemin nominal -- mais son echec
revenait au **froid integral** : chaque `_work` ecarte (2353 en 9 jours, cf
`pool.log`) ou premier spawn re-descendait le pack HTTPS complet (5,49 Gio,
mesure run 36420237212). Le maillon 3 supprime ce cout : un **miroir bare local**
pose une fois, dont les repos de slot empruntent les objets via **git alternates**.

| Piece | Fonction | Effet |
|---|---|---|
| Miroir | `~/CoursIA-runners-p0/objects-mirror.git` (pose hors bande, une fois) | le contenu traverse le reseau UNE fois pour huit slots (~5,5 Gio au total, pas par slot froid) |
| Maintenance | `mirror_refresh` (boot + tick 30 s, throttle `MIRROR_REFRESH_EVERY`=300 s, `flock -n` fd 8 sur `mirror.lock`) | fetch incrementalement `+refs/*:refs/*` ; les emprunteurs alternates lisent sans verrou (objets immuables, append-only) |
| Branchement a chaud | `ensure_alternates` (sur chaque `_work` restaure, idempotent : une ligne par miroir) | un fetch negocie en pretendant tenir tout le miroir -> delta HTTPS = contenu reellement nouveau ; un blob promisor manquant (#14801 sig. (b), #18312) se materialise depuis le miroir AVANT qu'un lazy-fetch reseau ne puisse echouer |
| Semis a froid | `seed_work` (quand il n'y a pas de parc, ou qu'il est ecarte) | pre-materialise `_work/CoursIA/CoursIA` par `git clone --shared --no-checkout` du miroir puis rebascule `origin` sur HTTPS : `checkout@v4` trouve un repo, fetch quasi nul, `checkout --force` materialise depuis les objets locaux |

**Provision du miroir (une fois, hors bande -- le pool ne le clone pas lui-meme) :**

```bash
wsl.exe -d Ubuntu -- bash -lc 'git clone --mirror https://github.com/jsboige/CoursIA.git /home/jesse/CoursIA-runners-p0/objects-mirror.git'
```

**Fail-open par construction** : miroir absent => `mirror_refresh`,
`ensure_alternates` et `seed_work` rendent 0 sans rien ecrire, et le parc se
comporte exactement comme avant ce maillon (slot froid integral, nominal
d'avant). Le miroir est une acceleration, jamais une dependance.

Sondes (meme contrat que `POOL_PROBE=mint-token`) : `POOL_PROBE=mirror-refresh`,
`POOL_PROBE=seed`, `POOL_PROBE=alternates`. Banc :
`test_pool_alternates.sh` (cinq cas -- refresh incremental gagne le commit du
remote, semis clone `--shared` avec origin rebascule, objets resolvables sans
reseau, idempotence alternates, fail-open sans miroir).

**Ordre de deploiement** (le PR depot ne deploye rien tout seul) : merger la PR,
puis deployer la copie `D:` puis la copie WSL (backup + `install -m 0755`,
securite de la section « Sequence de deploiement »), puis verifier par
`POOL_PROBE=seed` cote WSL. Un redemarrage du pool n'est PAS requis : le
`restore_work` du prochain spawn appelle le semis -- mais la nouvelle pool.sh ne
tourne qu'apres relance (tache planifiee ou fin du superviseur courant).
