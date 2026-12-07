#!/bin/bash
# Entrypoint script for Qwen3 TTS vLLM-Omni server
# Provides OpenAI-compatible /v1/audio/speech endpoint

MODEL_NAME="Qwen/Qwen3-TTS-12Hz-1.7B-${MODEL_TYPE:-CustomVoice}"

echo "Starting Qwen3-TTS vLLM-Omni server..."
echo "Model: $MODEL_NAME"
echo "Task Type: ${MODEL_TYPE:-CustomVoice}"
echo "GPU Memory Utilization: ${GPU_MEMORY_UTILIZATION:-0.6}"
echo "Port: ${PORT:-8000}"
echo "KV cache budget: ${QWEN_KV_CACHE_BYTES:-profiled by the engine}"

# HuggingFace, never ModelScope -- and the flag must be ABSENT, not "false".
# vllm_omni 0.16.0 resolves it with `os.environ.get("VLLM_USE_MODELSCOPE", False)`
# (vllm_omni/entrypoints/omni.py:115): the string "false" is truthy in Python, so any
# non-empty value -- "false" included -- selects the ModelScope hub. Measured
# 2026-11-25: every cold start resolved the model through modelscope, whose anonymous
# metadata call fails intermittently ("Authentication token does not exist, failed to
# access model ... may not exist or may be private"), and the container could no
# longer start at all (15 restarts in 4 min). Unset = HuggingFace path, where the
# repository is public (apache-2.0).
unset VLLM_USE_MODELSCOPE

# Explicit KV cache budget, in bytes. Without it, vllm-omni 0.16.0 measures the budget
# itself, and without `pid: host` that measurement falls back to the free-memory deltas
# of the WHOLE card during the profile (vllm_omni/worker/base.py, determine_available_memory,
# "profiling fallback"): a neighbour's growth is charged to the engine. Same configuration,
# two outcomes: 3.52 GiB on 2026-11-25, 0.0 GiB on 2026-11-27 (startup failure in
# _check_enough_kv_cache_memory). With the budget given, the profile still runs and the given
# value is returned as is. Measured 2026-12-02 with 1073741824, stage 0: "Using explicit
# kv_cache_memory_bytes: 1.0 GiB", then "GPU KV cache size: 9,360 tokens".
# An empty or unset variable keeps the engine's own profiling.
KV_ARGS=()
if [ -n "${QWEN_KV_CACHE_BYTES:-}" ]; then
    KV_ARGS=(--kv-cache-memory-bytes "${QWEN_KV_CACHE_BYTES}")
fi

# Launch vLLM-Omni server with TTS support
# The --omni flag enables multi-modal (audio) support
# The --stage-configs-path is required for Qwen3-TTS
exec vllm serve "$MODEL_NAME" \
    --stage-configs-path /usr/local/lib/python3.12/dist-packages/vllm_omni/model_executor/stage_configs/qwen3_tts.yaml \
    --omni \
    --host 0.0.0.0 \
    --port "${PORT:-8000}" \
    --gpu-memory-utilization "${GPU_MEMORY_UTILIZATION:-0.6}" \
    --trust-remote-code \
    --enforce-eager \
    "${KV_ARGS[@]}"
