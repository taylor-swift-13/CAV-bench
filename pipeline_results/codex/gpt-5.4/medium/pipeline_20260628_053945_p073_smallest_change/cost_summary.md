# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `556.98`
- Total tokens: input_tokens=`1455469`, output_tokens=`28117`, total_tokens=`1483586`, cached_input_tokens=`1361280`, reasoning_output_tokens=`18211`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 363.14 | 1220044 | 18096 | 1238140 | 1152512 | 11227 |
| eval | codex | gpt-5.4 | medium | Fail | 193.84 | 235425 | 10021 | 245446 | 208768 | 6984 |
| **total** |  |  |  |  | **556.98** | **1455469** | **28117** | **1483586** | **1361280** | **18211** |

