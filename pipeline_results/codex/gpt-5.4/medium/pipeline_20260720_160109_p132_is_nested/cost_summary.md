# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1657.19`
- Total tokens: input_tokens=`1087399`, output_tokens=`12418`, total_tokens=`1099817`, reasoning_output_tokens=`4846`, cached_input_tokens=`1026816`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1256.39 | 1087399 | 12418 | 1099817 | 4846 | 1026816 |
| eval | codex | gpt-5.4 | medium | Fail | 400.80 | — | — | — | — | — |
| **total** |  |  |  |  | **1657.19** | **1087399** | **12418** | **1099817** | **4846** | **1026816** |

