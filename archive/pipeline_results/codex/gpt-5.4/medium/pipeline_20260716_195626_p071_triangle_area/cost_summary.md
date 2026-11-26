# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1051.73`
- Total tokens: input_tokens=`2825328`, output_tokens=`44552`, total_tokens=`2869880`, cached_input_tokens=`2539776`, reasoning_output_tokens=`16355`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 955.37 | 2629198 | 40971 | 2670169 | 2377472 | 15281 |
| eval | codex | gpt-5.4 | medium | Fail | 96.36 | 196130 | 3581 | 199711 | 162304 | 1074 |
| **total** |  |  |  |  | **1051.73** | **2825328** | **44552** | **2869880** | **2539776** | **16355** |

