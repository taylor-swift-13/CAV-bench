# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1634.24`
- Total tokens: input_tokens=`446592`, output_tokens=`8044`, total_tokens=`454636`, cached_input_tokens=`396928`, reasoning_output_tokens=`2090`
- Approx-only stages (excluded from token total): verify (`verify_20260716_125513v_p060_sum_to_n`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1563.77 | 338744 | 5466 | 344210 | 304896 | 1285 |
| eval | codex | gpt-5.4 | medium | Success | 67.80 | 107848 | 2578 | 110426 | 92032 | 805 |
| verify | deterministic-fast-path | gpt-5.4 | medium | Success | 2.67 | — | — | — | — | — |
| **total** |  |  |  |  | **1634.24** | **446592** | **8044** | **454636** | **396928** | **2090** |

