# Chaine humour ICT-35 : comparaison inter-tailles (#20299)

- palier de tete : **qwen3.6-35b-a3b** (`humor_llm_chain_20299_27b`)
- protocole identique a chaque palier : meme graine, meme version de prompt, meme temperature, meme `top_p`, meme budget de tokens, meme ensemble d'items
- aucune moyenne entre paliers : chaque ligne est un palier

| palier | modele | kappa vs reference (n) | auto-accord banc (n) | au-dessus du hasard | rho profil | part label modal | tokens/item | lecture |
|---|---|---|---|---|---|---|---|---|
| humor_llm_chain_20299_0p8b | qwen3.5-0.8b | 0.103 (75) | 0.016 (20) | False | -0.24 | 76% | 604 | **NATURE** |
| humor_llm_chain_20299_4b | qwen3.5-4b | 0.508 (75) | 0.677 (20) | True | 0.56 | 56% | 597 | **AMPLITUDE** |
| humor_llm_chain_20299_27b | qwen3.6-35b-a3b | 0.655 (75) | 0.898 (20) | True | 0.72 | 48% | 1132 | **TETE** |

## humor_llm_chain_20299_0p8b — `qwen3.5-0.8b`
- items : 95 · enregistrements : 125
- lecture : **NATURE** — le profil du modele s'inverse sur la taxonomie (rho=-0.24)
- bande du hasard (auto-accord banc) : p95 = 0.016

## humor_llm_chain_20299_4b — `qwen3.5-4b`
- items : 95 · enregistrements : 125
- lecture : **AMPLITUDE** — le profil se conserve (rho=0.56), l'accord passe de 0.655 a 0.508
- ecart d'accord avec la tete : -0.147
- bande du hasard (auto-accord banc) : p95 = 0.194

## humor_llm_chain_20299_27b — `qwen3.6-35b-a3b`
- items : 95 · enregistrements : 125
- lecture : **TETE** — palier de tete de la comparaison
- bande du hasard (auto-accord banc) : p95 = 0.286


