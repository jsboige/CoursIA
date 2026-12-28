"""Client enseignant du hub vLLM, partage par les campagnes de generation.

Sorti de ``generate_teacher_corpus`` qui le reexporte : les appelants qui
ecrivent ``G.HubTeacher`` ou ``G.Reply`` restent inchanges.
"""
from __future__ import annotations

import json
import os
import time
import urllib.error
import urllib.request
from dataclasses import dataclass
from typing import Callable, Optional, Protocol

DEFAULT_HUB_URL = "http://192.168.0.47:5002/v1/chat/completions"
DEFAULT_MODEL = "qwen3.6-35b-a3b"
DEFAULT_API_KEY_ENV = "VLLM_API_KEY_MEDIUM"
DEFAULT_MAX_TOKENS = 300


# --------------------------------------------------------------------------
# Client enseignant
# --------------------------------------------------------------------------

@dataclass(frozen=True)
class Reply:
    """Ce qu'un maitre rend pour un prompt."""

    text: str
    completion_tokens: int
    finish_reason: str
    prompt_tokens: int = 0
    response_model: Optional[str] = None


class Teacher(Protocol):
    """Interface minimale : deux appels, la generation et le vote de reclassement."""

    def complete(self, prompt: str, *, max_tokens: int, temperature: float) -> Reply:
        """Rend une completion pour ``prompt``."""


class HubTeacher:
    """Client du hub vLLM (endpoint compatible OpenAI).

    Le dialecte *thinking* est porte ici et nulle part ailleurs : ce catalogue
    est servi par vLLM, qui lit ``chat_template_kwargs.enable_thinking``. Un
    ``enable_thinking`` au niveau racine est **ignore** et le budget part
    entierement en ``reasoning_tokens`` (contenu vide, ``finish_reason: length``).
    Certains modeles servis raisonnent malgre ce drapeau ; ``reasoning_effort``
    borne alors la part du budget, et n'est envoye que s'il est demande.
    """

    def __init__(self, url: str = DEFAULT_HUB_URL, model: str = DEFAULT_MODEL,
                 api_key: Optional[str] = None, api_key_env: str = DEFAULT_API_KEY_ENV,
                 timeout: float = 180.0, sleep: Callable[[float], None] = time.sleep,
                 reasoning_effort: Optional[str] = None):
        self.url = url
        self.model = model
        self.reasoning_effort = reasoning_effort
        self.api_key = api_key if api_key is not None else os.getenv(api_key_env)
        if not self.api_key:
            raise ValueError(
                f"{api_key_env} absente de l'environnement : le module ne pose aucun "
                "repli litteral (hygiene des secrets).")
        self.timeout = timeout
        self._sleep = sleep

    def complete(self, prompt: str, *, max_tokens: int = DEFAULT_MAX_TOKENS,
                 temperature: float = 0.8) -> Reply:
        request = {
            "model": self.model,
            "messages": [{"role": "user", "content": prompt}],
            "temperature": temperature,
            "max_tokens": max_tokens,
            "chat_template_kwargs": {"enable_thinking": False},
        }
        if self.reasoning_effort:
            request["reasoning_effort"] = self.reasoning_effort
        body = json.dumps(request).encode("utf-8")
        req = urllib.request.Request(self.url, data=body, headers={
            "Authorization": f"Bearer {self.api_key}",
            "Content-Type": "application/json",
        })
        last: Optional[Exception] = None
        for attempt in range(3):
            try:
                with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                    payload = json.load(resp)
                break
            except (urllib.error.URLError, TimeoutError, json.JSONDecodeError) as exc:
                last = exc
                if attempt == 2:
                    raise
                self._sleep(2.0 * (attempt + 1))
        else:  # pragma: no cover - la boucle sort par break ou raise
            raise RuntimeError("injoignable") from last
        choice = payload["choices"][0]
        usage = payload.get("usage") or {}
        message = choice.get("message") or {}
        return Reply(
            text=(message.get("content") or "").strip(),
            completion_tokens=int(usage.get("completion_tokens") or 0),
            finish_reason=str(choice.get("finish_reason") or ""),
            prompt_tokens=int(usage.get("prompt_tokens") or 0),
            response_model=payload.get("model"),
        )
