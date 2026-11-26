# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `442.77`
- Total tokens: input_tokens=`1413657`, output_tokens=`13092`, total_tokens=`1426749`, cached_input_tokens=`1286656`, reasoning_output_tokens=`2949`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 278.47 | 978152 | 8003 | 986155 | 889856 | 1997 |
| eval | codex | gpt-5.4 | medium | Fail | 164.30 | 435505 | 5089 | 440594 | 396800 | 952 |
| **total** |  |  |  |  | **442.77** | **1413657** | **13092** | **1426749** | **1286656** | **2949** |

