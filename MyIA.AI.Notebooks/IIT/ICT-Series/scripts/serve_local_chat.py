# -*- coding: utf-8 -*-
"""Canal de service local pour la chaine humour : endpoint OpenAI-compatible
adosse a transformers (#20299).

Pourquoi ce script existe
-------------------------

Les paliers deja mesures de l'echelle humour (0.8B, 4B, tete 35B-A3B) ont ete
servis par **vLLM**. Le rung **2B** ne l'a jamais ete : sur le poste qui l'a
mesure, vLLM n'est installe ni dans le Python du depot ni dans WSL, et le
GPU disponible ne permettait pas de faire tourner le 9B en bf16. Le poste
dispose en revanche de torch + CUDA et de ~10 Go libres sur sa 3090 : le
rung 2B y est mesurable.

Ce script rend donc **le meme contrat** que le endpoint vLLM
(`/v1/chat/completions`), pour que `scripts/run_humor_llm_chain.py`
s'y branche **sans adaptation du transport**, et que l'artefact produit
soit comparable aux paliers deja mesures. Le client, lui, a evolue depuis
(#30602 : lecture d'une sortie tronquee) : les champs de protocole sont
restes identiques, et la coupure est tracee dans l'artefact
(`measures.raisons_tronquees`), ce qui rend visible la difference de
traitement avec les paliers mesures avant ce correctif.

Trois garanties de fidelite au protocole de la chaine
-----------------------------------------------------

1. **Sortie structuree par decodage contraint.** La chaine envoie un schema
   JSON strict (`ict.humor_llm_chain._response_schema`). vLLM l'imposait par
   decodage guide ; sans contrainte, un modele de cette taille invente la
   cle de sortie (`"categorie"` au lieu de `"label"`) et la mesure change de
   nature. Le decodeur contraint d'origine est ici `lm-format-enforcer`
   (meme famille d'outil que le decodage guide de vLLM) ; le script ne
   **reinterprete jamais** une sortie pour la faire passer.
2. **Nom servi = modele reellement charge.** L'artefact trace le nom servi
   ; un fichier nomme d'apres un rung ne prouve rien (#20299 : le nom d'un
   artefact n'est pas sa provenance).
3. **Greedy.** La chaine tourne a temperature 0 : pour une composition de
   lot donnee, la generation est deterministe. La composition du lot peut
   en revanche inverser une quasi-egalite (bf16, bourrage a gauche) :
   mesure sur un item (`arg-1.3.4`), qui part en derive en lot de 4
   (2 000 jetons) et s'arrete a 123 jetons seul. Une sortie tronquee
   n'est plus rejetee en bloc : depuis le correctif d'etiqueteur
   (#30602), le client de la chaine lit l'etiquette telle que le modele
   l'a emise quand elle est complete, conserve la justification coupee
   comme prefixe et trace la coupure (`raison_complete`,
   `measures.raisons_tronquees`). Avant ce correctif, le client rejetait
   la sortie entiere et reessayait a budget double. La regle de mesure
   reste la meme : ce qui est lu est ce que le modele a ecrit, jamais une
   reinterpretation du script.

Le lot (plusieurs requetes regroupees) est un choix de **debit**, qui
change le temps, pas la mesure. Mesure sur un lot de 4 (128 jetons pour la
ligne la plus longue, RTX 3090) : 136,3 s. Le **decodeur contraint** n'en
pese qu'une part mesuree : sa construction, refaite a chaque lot, coute 4 a
6 s, et la fonction de contrainte est chronometree a 18,5 s au plus -- un
majorant, car la copie hote de la sortie generee attend les passes avant en
cours ; son cout propre est d'environ 5 ms par appel. Hors de la fonction,
transformers applique le masque des jetons autorises (23 ms par appel pour
un champ texte libre, ~247 000 jetons). Le solde se passe dans `generate`,
et n'est pas reparti davantage. En lot, `generate` complete les lignes
terminees par des jetons de bourrage : le script les retire, sinon le cout
en jetons de l'artefact serait faux.

Limites connues
---------------

- Un lot doit etre **homogene** en schema JSON et en echantillonnage
  (temperature, top_p, seed). Le serveur **eclate** le lot en sous-lots
  homogenes et construit un decodeur contraint **par sous-lot** : un lot qui
  melange deux schemas ne contraint jamais la ligne de schema different avec le
  schema de la premiere requete. Le client de la chaine
  (`scripts/run_humor_llm_chain.py`) garantit l'homogeneite par son
  sequencement des bras (A -> B -> C -> D).
- L'eclatement change le **debit**, pas la mesure : chaque sous-lot reste mesure
  de la meme facon, et le cout de construction du decodeur contraint (4 a 6 s)
  s'applique a un sous-lot.

Dependance hors du noyau du paquet
----------------------------------

`torch`, `transformers`, `fastapi`, `uvicorn` et `lm-format-enforcer`. Le
paquet `ict/` reste numpy-only : ce script vit dans `scripts/` et n'est
jamais importe par le paquet.

Usage :

    pip install lm-format-enforcer
    python scripts/serve_local_chat.py --model Qwen/Qwen3.5-2B \\
        --served-name qwen3.5-2b --device cuda:0 --port 5005

puis

    python scripts/run_humor_llm_chain.py \\
        --base-url http://127.0.0.1:5005/v1 --model qwen3.5-2b \\
        --env-file <fichier .env portant VLLM_API_KEY> \\
        --results ict/results/humor_llm_chain_20299_2b.json
"""

from __future__ import annotations

import argparse
import asyncio
import json
import sys
import time
import uuid
from typing import Any

import torch
import uvicorn
from fastapi import FastAPI

# `lm-format-enforcer` (0.11.3) attend `PreTrainedTokenizerBase` dans
# `transformers.tokenization_utils` ; transformers 5.x l'a deplace dans
# `transformers.tokenization_utils_base`. On rebranche l'ancien chemin plutot
# que de reinventer un decodeur contraint : l'outil reste le decodeur JSON
# contraint d'origine, seul l'import est recable.
import transformers.tokenization_utils as _transformers_tokenization_utils
from transformers.tokenization_utils_base import PreTrainedTokenizerBase as _PTB

_transformers_tokenization_utils.PreTrainedTokenizerBase = _PTB

from lmformatenforcer import JsonSchemaParser  # noqa: E402
from lmformatenforcer.integrations.transformers import (  # noqa: E402
    build_transformers_prefix_allowed_tokens_fn,
)
from pydantic import BaseModel  # noqa: E402
from transformers import AutoModelForCausalLM, AutoTokenizer  # noqa: E402

# Journal non bufferise : redirige vers un fichier, stderr est bufferise par
# blocs -- les lignes d'acces apparaissent alors avec des minutes de retard,
# et impossible d'attribuer une duree a un lot.
sys.stderr.reconfigure(line_buffering=True)

#: Marqueur de fin de raisonnement des modeles Qwen (le raisonnement est
#: servi a part, comme le fait vLLM).
FIN_PENSEE = "<｜end▁of▁thinking｜>"


class ChatRequest(BaseModel):
    """Requete ChatCompletion (sous-ensemble minimal du contrat OpenAI)."""

    model: str
    messages: list[dict]
    temperature: float = 0.0
    top_p: float = 1.0
    max_tokens: int = 2000
    seed: int | None = None
    response_format: dict | None = None


class Canal:
    """Le modele servi, son tokenizer, et le lot de requetes en cours."""

    def __init__(
        self,
        *,
        model_id: str,
        served_name: str,
        device: str,
        batch_size: int,
        batch_wait_s: float,
    ) -> None:
        self.served_name = served_name
        self.device = device
        self.batch_size = batch_size
        self.batch_wait_s = batch_wait_s
        self.tokenizer = AutoTokenizer.from_pretrained(model_id)
        self.tokenizer.padding_side = "left"
        if self.tokenizer.pad_token is None:
            self.tokenizer.pad_token = self.tokenizer.eos_token
        self.model = AutoModelForCausalLM.from_pretrained(
            model_id,
            dtype=torch.bfloat16,
            device_map=device,
        )
        self.model.eval()
        self.requetes: asyncio.Queue = asyncio.Queue()

    # -- schema ------------------------------------------------------------ #

    def schema(self, requete: ChatRequest) -> dict[str, Any] | None:
        """Le schema JSON impose par la requete, ordre canonique.

        Les deux bras de la chaine (rubric normal, rubric inverse) declarent
        le meme ensemble de cinq etiquettes dans un ordre different. Un
        ordre canonique unique permet de partager un decodeur contraint
        entre toutes les requetes d'un lot, sans changer l'ensemble des
        sorties autorisees.
        """
        if not requete.response_format:
            return None
        if requete.response_format.get("type") != "json_schema":
            return None
        schema = (requete.response_format.get("json_schema") or {}).get("schema")
        if not schema:
            return None
        proprietes = schema.get("properties") or {}
        etiquette = proprietes.get("label") or {}
        valeurs = etiquette.get("enum")
        if isinstance(valeurs, list):
            proprietes["label"] = {**etiquette, "enum": sorted(valeurs)}
        return schema

    # -- lot --------------------------------------------------------------- #

    def _signature(self, requete: ChatRequest) -> tuple[str, float, float, int | None]:
        """Ce qui doit etre homogene pour que deux requetes partagent un `generate`.

        La cle du schema est le JSON **trie** : deux requetes qui declarent le
        meme ensemble d'etiquettes dans des ordres differents ont la meme
        signature (l'ordre canonique est pose par `schema`). Une requete sans
        schema a la cle vide : elle ne partage un decodeur contraint avec
        personne.
        """
        schema = self.schema(requete)
        cle = json.dumps(schema, sort_keys=True) if schema is not None else ""
        return (cle, requete.temperature, requete.top_p, requete.seed)

    def repondre(self, requetes: list[ChatRequest]) -> list[dict[str, Any]]:
        """Traite un lot de requetes et rend une reponse par requete.

        Le lot est **eclate en sous-lots homogenes** avant le `generate` : deux
        requetes ne partagent un appel que si elles portent le meme schema JSON
        et les memes parametres d'echantillonnage (temperature, top_p, seed).
        Le decodeur contraint est donc construit sur un sous-lot entierement
        homogenous -- jamais a partir de la seule premiere requete du lot.

        Sans cet eclatement, un lot melangeant deux schemas contraindrait les
        deux lignes avec le schema de la premiere requete : une reponse hors
        taxonomie changerait la nature de la mesure (garantie 1 de la
        docstring), et le `temperature`, le `top_p` et la graine servis seraient
        ceux de la premiere requete, sans que le lot le dise.
        """
        groupes: dict[tuple[Any, ...], list[int]] = {}
        for index, requete in enumerate(requetes):
            groupes.setdefault(self._signature(requete), []).append(index)
        if len(groupes) > 1:
            tailles = sorted(len(indices) for indices in groupes.values())
            print(
                f"[lot] lot de {len(requetes)} eclate en {len(groupes)} sous-lots "
                f"homogenes (tailles {tailles}) : schema ou echantillonnage differents",
                file=sys.stderr,
                flush=True,
            )
        par_index: dict[int, dict[str, Any]] = {}
        for indices in groupes.values():
            resultats = self._repondre_groupe([requetes[index] for index in indices])
            for position, index in enumerate(indices):
                par_index[index] = resultats[position]
        return [par_index[index] for index in range(len(requetes))]

    def _repondre_groupe(self, requetes: list[ChatRequest]) -> list[dict[str, Any]]:
        """Traite un **sous-lot homogene** et rend une reponse par requete.

        Le sous-lot porte un seul schema JSON et un seul echantillonnage : le
        decodeur contraint construit ici vaut pour toutes ses lignes, et les
        `temperature`, `top_p` et `seed` servis sont ceux du sous-lot, pas ceux
        d'une requete voisine.
        """
        prompts = [
            self.tokenizer.apply_chat_template(
                requete.messages, tokenize=False, add_generation_prompt=True
            )
            for requete in requetes
        ]
        entrees = self.tokenizer(prompts, return_tensors="pt", padding=True).to(
            self.device
        )

        contrainte = None
        temps_contrainte = 0.0
        schema = self.schema(requetes[0])
        if schema is not None:
            parseur = JsonSchemaParser(schema)
            interne = build_transformers_prefix_allowed_tokens_fn(
                self.tokenizer, parseur
            )
            longueur_prompt = entrees["input_ids"].shape[1]

            def contrainte(batch_id, sent, _interne=interne, _long=longueur_prompt):
                # Le decodeur contraint ne doit voir que la **sortie** du modele.
                # Le prefixe de la conversation (rubric, texte de la blague)
                # n'est pas du JSON : l'outil le consomme et degenererait par
                # intermittence (sortie hors taxonomie). vLLM applique la
                # grammaire aux seuls jetons generes : on reproduit ce
                # contrat en retranchant le prompt.
                nonlocal temps_contrainte
                debut_contrainte = time.perf_counter()
                autorises = _interne(batch_id, sent[_long:])
                temps_contrainte += time.perf_counter() - debut_contrainte
                return autorises

        greedy = all(
            requete.temperature is None or requete.temperature <= 0.0
            for requete in requetes
        )
        graines = [requete.seed for requete in requetes]
        if graines and all(graine is not None for graine in graines):
            torch.manual_seed(graines[0])

        debut = time.perf_counter()
        with torch.no_grad():
            sortie = self.model.generate(
                **entrees,
                max_new_tokens=max(requete.max_tokens for requete in requetes),
                do_sample=not greedy,
                temperature=None if greedy else requetes[0].temperature,
                top_p=None if greedy else requetes[0].top_p,
                pad_token_id=self.tokenizer.pad_token_id,
                prefix_allowed_tokens_fn=contrainte,
            )

        longueur_prompt = entrees["input_ids"].shape[1]
        reponses = []
        for index, requete in enumerate(requetes):
            bruts = sortie[index][longueur_prompt:].tolist()
            # En lot, `generate` complete les lignes terminees par des
            # jetons de bourrage : sans cette coupe, `completion_tokens`
            # vaudrait le budget pour toutes les lignes et le cout en jetons
            # de l'artefact serait faux.
            fin = len(bruts)
            for position, jeton in enumerate(bruts):
                if jeton in (
                    self.tokenizer.pad_token_id,
                    self.tokenizer.eos_token_id,
                ):
                    fin = position + 1
                    break
            generes = bruts[:fin]
            texte = self.tokenizer.decode(generes, skip_special_tokens=True)
            content = self._sans_pensee(texte)
            termine = bool(generes) and generes[-1] == self.tokenizer.eos_token_id
            if termine:
                finish_reason = "stop"
            elif fin >= requete.max_tokens:
                finish_reason = "length"
            else:
                finish_reason = "stop"
            prompt_tokens = int(entrees["attention_mask"][index].sum().item())
            reponses.append(
                {
                    "id": f"chatcmpl-{uuid.uuid4().hex[:12]}",
                    "object": "chat.completion",
                    "created": int(time.time()),
                    "model": self.served_name,
                    "choices": [
                        {
                            "index": 0,
                            "message": {"role": "assistant", "content": content},
                            "finish_reason": finish_reason,
                        }
                    ],
                    "usage": {
                        "prompt_tokens": prompt_tokens,
                        "completion_tokens": int(len(generes)),
                        "total_tokens": prompt_tokens + int(len(generes)),
                    },
                }
            )
        # Une ligne par lot : duree, part du decodage contraint, et pour chaque
        # ligne ses jetons, sa fin et la longueur du texte. Un lot parti en
        # derivation (budget epuise, `fin=length`) se lit ici sans attendre la
        # fin de la campagne.
        journal = " | ".join(
            f"{reponse['usage']['completion_tokens']} jetons, "
            f"fin={reponse['choices'][0]['finish_reason']}, "
            f"{len(reponse['choices'][0]['message']['content'])} car."
            for reponse in reponses
        )
        print(
            f"[lot] taille={len(requetes)} duree={time.perf_counter() - debut:.1f}s "
            f"dont contrainte={temps_contrainte:.1f}s "
            f"max_new_tokens={max(requete.max_tokens for requete in requetes)} "
            f"-> {journal}",
            file=sys.stderr,
            flush=True,
        )
        return reponses

    @staticmethod
    def _sans_pensee(texte: str) -> str:
        if FIN_PENSEE in texte:
            return texte.split(FIN_PENSEE, 1)[1].strip()
        return texte.strip()

    # -- boucle ------------------------------------------------------------ #

    async def boucler(self) -> None:
        """Regroupe les requetes disponibles et les traite par lot."""
        boucle = asyncio.get_running_loop()
        while True:
            premiere = await self.requetes.get()
            lot = [premiere]
            limite = boucle.time() + self.batch_wait_s
            while len(lot) < self.batch_size:
                reste = limite - boucle.time()
                if reste <= 0:
                    break
                try:
                    lot.append(
                        await asyncio.wait_for(self.requetes.get(), timeout=reste)
                    )
                except asyncio.TimeoutError:
                    break
            try:
                reponses = await asyncio.to_thread(
                    self.repondre, [requete for requete, _ in lot]
                )
            except Exception as exc:  # noqa: BLE001 -- l'erreur part a l'appelant
                for _, futur in lot:
                    if not futur.done():
                        futur.set_exception(exc)
                continue
            for (_, futur), reponse in zip(lot, reponses):
                if not futur.done():
                    futur.set_result(reponse)


def parse_args() -> argparse.Namespace:
    parseur = argparse.ArgumentParser(description=__doc__)
    parseur.add_argument("--model", required=True, help="identifiant HF du modele")
    parseur.add_argument(
        "--served-name",
        default=None,
        help="nom servi annonce dans la trace (defaut : le nom du modele)",
    )
    parseur.add_argument("--device", default="cuda:0")
    parseur.add_argument("--port", type=int, default=5005)
    parseur.add_argument("--batch-size", type=int, default=4)
    parseur.add_argument("--batch-wait-s", type=float, default=1.5)
    return parseur.parse_args()


def main() -> int:
    args = parse_args()
    canal = Canal(
        model_id=args.model,
        served_name=args.served_name or args.model,
        device=args.device,
        batch_size=args.batch_size,
        batch_wait_s=args.batch_wait_s,
    )
    app = FastAPI()

    @app.on_event("startup")
    async def _demarrage() -> None:
        asyncio.create_task(canal.boucler())

    @app.get("/v1/models")
    def _modeles() -> dict[str, Any]:
        return {
            "object": "list",
            "data": [{"id": canal.served_name, "object": "model"}],
        }

    @app.post("/v1/chat/completions")
    async def _chat(requete: ChatRequest) -> dict[str, Any]:
        futur = asyncio.get_running_loop().create_future()
        await canal.requetes.put((requete, futur))
        return await futur

    uvicorn.run(app, host="127.0.0.1", port=args.port)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
