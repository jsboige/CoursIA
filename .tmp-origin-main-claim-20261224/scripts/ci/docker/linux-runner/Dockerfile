# Runner GitHub Actions Linux conteneurise (mission #13378, dispatch ai-01
# 2026-08-31 : levier Docker plutot que WSL nu sur po-2024).
#
# Cycle de vie : conteneur --rm, runner --ephemeral (AU PLUS UN JOB puis
# desenregistrement natif). Toute l'invocation passe par l'environnement
# ACTIONS_RUNNER_INPUT_* (jamais --token en argv) -- cf manage_self_hosted_runner.py
# et docs/ci/self-hosted-runners.md.
#
# Isolation : utilisateur non-root, no-new-privileges au lancement, AUCUN
# passthrough GPU (contrainte user : la machine sert aussi de workstation
# GPU). Work dir sur volume nomme PAR SLOT (persistant, #14285 -- cache de
# depot, jamais un bind hote) : sur grace UNIQUEMENT parce qu'aucun code de
# fork n'atteint ces runners ; retirer la persistance avant tout trigger
# pull_request. Cf supervise.sh et docs/ci/self-hosted-runners.md.

FROM ubuntu:24.04

ARG RUNNER_VERSION=2.338.0
# Checksum officiel de la release v2.338.0 (notes de release actions/runner).
ARG RUNNER_SHA256=af4b794c1bc41d73d40535e3fe092a39f9679cd8d965954c2aca25a05ca41d32

ENV DEBIAN_FRONTEND=noninteractive
# python-is-python3 : les workflows stdlib-only appellent `python` nu
# (check-navlinks, job 100021313259 : exit 127 "python: not found" alors
# que python3 etait present).
# lsb-release : actions/setup-python@v5 avec `cache: pip` appelle
# `lsb_release -i -r -s` pour construire la cle de cache -- sans lui, le job
# meurt sur "Unable to locate executable file: lsb_release" APRES avoir installe
# Python (Scripts Tests (CPU), run 33618470607). zstd : actions/cache et
# upload-artifact l'utilisent, sinon repli gzip (fonctionne, plus lent).
# Deliberement PAS sudo : les conteneurs tournent en --security-opt=no-new-
# privileges, il serait inerte et affaiblirait la posture.
# PEP 668 : Debian marque son Python systeme `externally-managed`, donc
# `pip install <x>` est REFUSE la ou il passe sur ubuntu-latest -- un workflow
# qui fait `import yaml || pip install pyyaml` meurt sur le pip (run
# 33651913220, Unique Check-Run Names Guard). Le conteneur est jetable : lui
# rendre le comportement de la machine GitHub-hosted qu'il remplace est le
# but, pas un risque. python3-yaml en plus, pour que le cas courant n'ait meme
# pas besoin de pip (pas d'aller-retour reseau).
ENV PIP_BREAK_SYSTEM_PACKAGES=1

RUN apt-get update \
    && apt-get install -y --no-install-recommends \
       ca-certificates curl git jq unzip tar gzip xz-utils python3 python3-pip python-is-python3 python3-yaml \
       libicu74 \
       lsb-release zstd wget \
    && rm -rf /var/lib/apt/lists/*

# Tarball runner epingle par SHA-256 (meme discipline que les profils
# self_hosted_runner_profiles.json). Extraction vers /opt/runner-dist (source
# vierge), puis copie vers /opt/runner : en mode persistent (#14329), un volume
# de config monte sur /opt/runner masque les binaires -- l'entrypoint les
# restaure depuis runner-dist au boot. En ephemeral, le layout est inchangé.
ADD https://github.com/actions/runner/releases/download/v${RUNNER_VERSION}/actions-runner-linux-x64-${RUNNER_VERSION}.tar.gz /tmp/runner.tar.gz
RUN echo "${RUNNER_SHA256}  /tmp/runner.tar.gz" | sha256sum -c - \
    && mkdir -p /opt/runner-dist /opt/runner \
    && tar xzf /tmp/runner.tar.gz -C /opt/runner-dist \
    && cp -a /opt/runner-dist/. /opt/runner/ \
    && rm /tmp/runner.tar.gz

# /opt/hostedtoolcache : point de montage du volume persistant (supervise.sh).
# Cree ET possede par runner ici pour que le volume nomme herite cette
# propriete a sa premiere creation -- sinon il serait root:root et les
# actions setup-* echoueraient en EACCES sous l'utilisateur non-root.
# Idem /opt/runner-dist : restaure par l'entrypoint dans un volume runner:runner.
RUN useradd -m -u 1001 runner \
    && mkdir -p /home/runner/_work /opt/hostedtoolcache \
    && chown -R runner:runner /opt/runner /opt/runner-dist /home/runner /opt/hostedtoolcache

# gh CLI : requis par les guards metadata (check_pr_perimeter POST sa label
# via gh ; sans gh, les organs sous `2>/dev/null || true` rendent exit 0 SANS
# poster -- un vert fabrique, cf #14294). Pin SHA-256 comme le tarball runner.
ARG GH_VERSION=2.99.0
ARG GH_SHA256=ed4960225d2833e04a61590d9fa2b5773d147f3aa375459e5466a40c102f3832
ADD https://github.com/cli/cli/releases/download/v${GH_VERSION}/gh_${GH_VERSION}_linux_amd64.tar.gz /tmp/gh.tar.gz
RUN echo "${GH_SHA256}  /tmp/gh.tar.gz" | sha256sum -c - \
    && tar xzf /tmp/gh.tar.gz -C /tmp \
    && install -m 0755 /tmp/gh_${GH_VERSION}_linux_amd64/bin/gh /usr/local/bin/gh \
    && rm -rf /tmp/gh.tar.gz /tmp/gh_${GH_VERSION}_linux_amd64

# Cache d'archives d'actions (#14853, A1).
#
# Codeload sert les archives d'actions a un debit qui oscille (mesure du
# 2026-09-06 : 1 936 a 39 530 o/s). Sous ~16 Ko/s, l'archive de
# actions/setup-python (1 569 541 octets mesures) demande plus de 100 s, le
# runner abandonne trois fois, et le job meurt sur `Set up job` -- AVANT le
# moindre checkout, donc avant toute ligne du depot. Toutes les PRs ouvertes
# portent alors un rouge requis que rien dans le depot n'explique.
#
# Ces archives sont, par construction, identiques a chaque run : le runner sait
# les lire depuis un repertoire de cache (ActionManager.cs,
# PrepareRepositoryAsync, verifie au pin v2.337.0, predecesseur du
# RUNNER_VERSION courant) :
#   $ACTIONS_RUNNER_ACTION_ARCHIVE_CACHE/<owner>_<repo>/<sha_resolu>.tar.gz
# On les embarque donc une fois, au build, plutot que de les re-telecharger a
# chaque job. La resolution tag->SHA se fait ICI avec le meme mecanisme que le
# runner (git ls-remote + deref ^{} des tags annotes), pour que la cle ecrite
# au build soit exactement celle que le runner cherchera au run : mesure de
# controle, actions/setup-python@v5 resout a26af69be951a..., le SHA meme present
# dans le log d'echec de #14853.
#
# Le script echoue si une seule action manque : un cache partiel serait un fix
# qui a l'air fait et ne l'est pas (--allow-partial existe pour l'assumer).
# La liste des actions se mesure, elle ne se devine pas ; le garde
# scripts/tests/test_action_cache_seed_guard.py la compare aux workflows.
#
# L'image lean (Dockerfile.lean) fait `FROM coursia-linux-runner` : elle herite
# du repertoire et des deux ENV ci-dessous, sans duplication.
COPY seed_action_cache.py /opt/seed/seed_action_cache.py
RUN python3 /opt/seed/seed_action_cache.py --cache-dir /opt/actions-cache \
    && chown -R runner:runner /opt/actions-cache \
    && rm -rf /opt/seed

ENV ACTIONS_RUNNER_ACTION_ARCHIVE_CACHE=/opt/actions-cache

# A4 de #14853 nomme `ACTIONS_RUNNER_HTTP_TIMEOUT` : cette variable N'EXISTE PAS
# (Constants.cs du runner ne declare que ACTION_ARCHIVE_CACHE et
# SYMLINK_CACHED_ACTIONS -- verifie au pin v2.337.0). Le levier reel est
# GITHUB_ACTIONS_RUNNER_HTTP_TIMEOUT (Runner.Sdk/Util/VssUtil.cs, deux sites),
# en SECONDES, clampe a [100, 1200] ; la valeur par defaut qu'il faut battre est
# 100. Filet pour les actions HORS cache : a 420 s, 1,5 Mo passe jusqu'a
# ~3,7 Ko/s au lieu d'echouer.
ENV GITHUB_ACTIONS_RUNNER_HTTP_TIMEOUT=420

USER runner
WORKDIR /opt/runner

# work_cache_health.sh : moitie executante de #15105, sourcee par l'entrypoint
# au demarrage de chaque conteneur (controle du cache _work persistant).
# Copie dans runner-dist AUSSI : un volume persistent restaure tout le layout
# depuis la source, entrypoint inclus (#14329).
COPY --chown=runner:runner work_cache_health.sh /opt/runner/work_cache_health.sh
COPY --chown=runner:runner entrypoint.sh /opt/runner/entrypoint.sh
COPY --chown=runner:runner work_cache_health.sh /opt/runner-dist/work_cache_health.sh
COPY --chown=runner:runner entrypoint.sh /opt/runner-dist/entrypoint.sh
RUN chmod +x /opt/runner/entrypoint.sh /opt/runner-dist/entrypoint.sh

ENTRYPOINT ["/opt/runner/entrypoint.sh"]
