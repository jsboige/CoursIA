# Leg coursia-runner de po-2027 (Linux, ephemere)

Slots Docker Linux pour le pool `coursia-linux`, en mode **ephemere** : un job par
enregistrement, puis le conteneur se retire et le superviseur en demarre un neuf.
La machine reste un poste de travail — les caps sont dimensionnes pour que l'hote
prime.

## Manifeste

| Fichier | Role |
|---|---|
| `coursia-runner-start.sh` | Enveloppe du legs : budget CPU/memoire, jeton, `DOCKER_HOST`, gardes, puis `exec supervise.sh` |
| `coursia-ci.slice` | Slice cgroup qui borne l'ensemble (memoire, swap, cpu) |
| `coursia-runner.service` | Unite systemd du superviseur, rattachee a la slice |
| `coursia-socket.conf` | Drop-in de `docker.service` (vide les references Requires/After a docker.socket, epingle l'ExecStart sur /var/run/docker-ce.sock) |
| `docker.service` | Override complet de l'unite Docker (necessaire sur ce systemd) |
| `install-keepalive-task.ps1` | Tache Windows qui re-arme le porteur toutes les 5 min (self-heal) |
| `coursia-runner.service.d/60-link-guard.conf` | Drop-in d'environnement de la porte et de la veille de lien facture (#28916) : `ROO_EXTENSIONS_ROOT`, `WSL_INTEROP`, `PATH` avec Windows PowerShell |

Le pont Windows `persist/launch-runner.sh` et le porteur `hold-runner.ps1` sont
communs a toutes les machines ; seul `install-keepalive-task.ps1` est propre a ce
poste.

## Pourquoi un porteur, et pourquoi il ne suffit pas

WSL reape une distro des que le dernier client sort, **meme** avec systemd en
PID 1, le service actif et les slots online (mesure fondatrice du 2026-09-02,
consignee dans `persist/hold-runner.ps1`). Un reveil one-shot ne tient donc rien :
le porteur est un `wsl.exe` detache qui demarre le service puis dort.

Mesure du 2026-10-24 (cette machine) : ce porteur vit exactement aussi longtemps
que la distro. Un `wsl --shutdown` — ce que fait Docker Desktop a chaque
redemarrage — les tue ensemble.

| Evenement | Heure (CEST) | Effet mesure |
|---|---|---|
| Porteur spawn (pid 38780) | 23:32:22 | slots online |
| `wsl --shutdown` (Docker Desktop) | 23:54:02 | distro et porteur morts ; 4 slots disparus de GitHub |
| Boot suivant, autostart systemd | 23:54:12 | `docker.service` + `coursia-runner.service` actifs |
| Slots de nouveau online | ~23:54:2x | 4/4, sans intervention |

Le redemarrage se rétablit donc seul **cote runner** ; ce qui manquait est le
porteur. Sans lui, la distro est a nouveau reapee des que le dernier client
sort, et les slots disparaissent en silence — le seul symptome est leur absence.

## Installation

1. Fichiers systeme (sous WSL root) : `coursia-ci.slice`, `coursia-runner.service`,
   `coursia-socket.conf`, `docker.service` aux emplacements systemd.
2. Pont et porteur Windows : `persist/launch-runner.sh` +
   `%USERPROFILE%\.coursia-runner\hold-myia-po-2027.ps1`.
3. Tache logon (creee en eleve, une seule fois) : action
   `C:\Program Files\Git\bin\bash.exe -lc "<depot>/persist/launch-runner.sh 4"`.
4. Tache de rattrapage, **non elevee** :

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File install-keepalive-task.ps1          # dry-run
powershell -NoProfile -ExecutionPolicy Bypass -File install-keepalive-task.ps1 -Apply   # ecrit
```

L'appel est idempotent : porteur vivant, `hold-myia-po-2027.ps1` se contente d'un
`systemctl start` one-shot.

## Garde de lien facture (#28916) — etat mesure et pose

Mesure du 2026-12-20 (lecture seule, a sec) : **rien du dispositif #28916
n'etait pose sur ce siege** — wrapper du 25/10 sans porte ni veille, holder du
3/09 sans lecteur de verdict (`link-verdict.ps1` et `link-probe-root.txt`
absents de `%USERPROFILE%\.coursia-runner\`), unite sans environnement
(`Environment=` vide). Seule la garde de lancement Windows
(`Coursia-Keep-LinkGuard.ps1`) fermait le demarrage ; un runner deja en marche
n'etait jamais arrete quand le lien devenait facture (239 cycles « avec
travail » entre 20 h et 10 h le 19-20/12 pendant le passage sur le telephone,
forfait mobile a 80 %, mesure Maintenance).

La pose compte quatre gestes, dans cet ordre. Les gestes 1 et 2 ne coupent
rien ; la veille du geste 3 arrete `coursia-runner.service` (et
`coursia-ci.slice`) sur verdict `BILLED` — c'est une regle qui arrete un
service : releve du gel des coupures du 17/12, **ne pas la poser sans l'ordre
du user** (registre global, `ASK-USER` de la lane).

1. **Holder corrige** (Windows, non eleve ; dry-run par defaut) :
   `install-holder-guard.ps1 -Seat po-2027 -HolderName hold-myia-po-2027.ps1 -ProbeRoot D:\dev\roo-extensions`
   puis le meme appel avec `-Apply`. Il sauvegarde l'existant en
   `.bak-<horodatage>` et relit le verdict que le lecteur installe obtient.
2. **Fichiers systeme** (WSL root) :
   - `/etc/systemd/system/coursia-runner.service.d/60-link-guard.conf` = copie
     du `coursia-runner.service.d/60-link-guard.conf` de ce dossier ;
   - `/usr/local/bin/coursia-runner-start.sh` = copie du
     `coursia-runner-start.sh` de ce dossier, posee vers un fichier temporaire
     puis `mv` (nouvel inode : le bash du service en cours garde l'ancien
     fichier ouvert) ; sauvegarde de l'ancien a cote (`*.bak-<horodatage>`) ;
   - `systemctl daemon-reload` — pas de redemarrage : la porte prend effet au
     prochain demarrage.
   - Essai fidele avant de compter dessus : une unite transitoire
     (`systemd-run --quiet --wait --pipe --collect`) avec les trois variables
     du drop-in qui execute `link-guard.sh` doit rendre `GO link-unbilled`
     (sinon `UNKNOWN reason=...`, et la porte refuserait tout demarrage).
     Mesure du 2026-12-20 dans cet environnement : `UNBILLED profile='Livebox-7860'`,
     `GO link-unbilled` ; sans le `PATH` du drop-in : `UNKNOWN reason=powershell-5.1-missing`.
     Cet essai ne couvre pas le wrapper. Mesure du 2026-12-21 (#33203) : sous
     systemd, `coursia-runner-start.sh` posait son propre `PATH` restreint, qui
     ecrasait celui du drop-in ; la porte, lancee par le wrapper, rendait
     `REFUSE link-verdict-unknown ... reason=powershell-5.1-missing` a chaque
     tentative (33 de 01:06Z a 03:46Z, un toutes les 5 minutes), sur un lien que
     le contrat rendait `UNBILLED` -- refus ferme, donc aucune fuite, mais
     aucun redemarrage. Depuis #33203 le wrapper ajoute lui-meme le dossier de
     Windows PowerShell a son `PATH` (bloc repere dans le fichier, temoin
     « cas 6 » de `test_link_verdict_guard.sh`) ; le `PATH` du drop-in n'est
     plus ce qui tient la porte et peut rester.
3. **Veille pour l'instance en marche** (sans redemarrer le service) :
   `systemd-run --unit=coursia-link-watch --collect` avec les memes variables
   d'environnement, `/bin/bash <depot>/scripts/ci/docker/linux-runner/persist/link-watch.sh`.
   Sur `BILLED` : `systemctl --no-block stop coursia-runner.service` et
   `coursia-ci.slice` (sans `mask`). L'arret de l'unite est gracieux
   (`ExecStop` = sentinel, `TimeoutStopSec=900`). La tache Keep relance au
   retour d'un lien libre ; des lors porte et veille repartent avec le service
   (`link-guard-boot.sh` demarre la veille en enfant de l'unite, journal
   `/var/lib/coursia-runner/link-watch.log`). L'unite transitoire, elle, ecrit
   au journal systemd (`journalctl -u coursia-link-watch`).
   Retour arriere : `systemctl stop coursia-link-watch` ; retrait du drop-in +
   `daemon-reload` + remise du wrapper sauvegarde.
4. **Preuve** : ligne `link-watch` au journal a chaque minute ; sur lien
   facture, `ActiveState` du service passe a `inactive` dans la minute.

## Retrait

```powershell
schtasks /Delete /TN "Coursia-LinuxRunners-Keep" /F   # tache de rattrapage
schtasks /Delete /TN "Coursia-LinuxRunners" /F        # tache logon (en eleve)
```

Puis `supervise.sh stop` **avant** toute extinction : l'arret gracieux laisse le
job en vol se terminer, une extinction brutale le tue.

## Limite connue, a ne pas maquiller

Un `wsl --shutdown` tue les jobs en vol, et GitHub laisse alors le job
`in_progress` jusqu'a detection de la perte du runner. Cas mesure le
2026-10-24 : run `40129334303`, job `120977484412` sur
`myia-po-2027-linux-docker-4`, demarre 21:53:45Z, fige a l'etape 5 a 21:53:53Z,
soit 9 s avant le shutdown de 21:54:02Z (journal evenementiel Windows du
2026-10-24 : NIC de la VM demonte a 21:54:03Z, recree au boot suivant a
21:54:12Z ; Docker Desktop redemarre a 21:54:19Z). Le leg ne peut pas s'en proteger : la
cause est externe (redemarrage de Docker Desktop). Ce qu'il peut faire, et que
la tache de rattrapage fait, est de revenir en ligne sans intervention.

## Deregistration propre

Le mode ephemere se desinscrit seul : apres chaque job, le conteneur ecrit
`Removed .credentials` / `Removed .runner` et rend son jeton d'enregistrement.
Un `supervise.sh stop` arrete les slots sans laisser d'enregistrement orphelin ;
le registre GitHub oscille donc en fonctionnement normal (une entree par slot
present a l'instant de la lecture).
