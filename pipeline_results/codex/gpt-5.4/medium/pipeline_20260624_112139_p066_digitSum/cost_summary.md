# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1393.83`
- Total tokens: input_tokens=`8731325`, output_tokens=`53834`, total_tokens=`8785159`, cached_input_tokens=`8389248`, reasoning_output_tokens=`25245`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 429.31 | 1157860 | 18387 | 1176247 | 1093888 | 13573 |
| eval | codex | gpt-5.4 | medium | Success | 127.35 | 190869 | 5963 | 196832 | 162304 | 3592 |
| verify | codex | gpt-5.4 | medium | Success | 837.17 | 7382596 | 29484 | 7412080 | 7133056 | 8080 |
| **total** |  |  |  |  | **1393.83** | **8731325** | **53834** | **8785159** | **8389248** | **25245** |

