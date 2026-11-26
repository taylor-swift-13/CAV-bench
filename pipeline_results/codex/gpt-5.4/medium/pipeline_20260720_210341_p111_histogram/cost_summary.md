# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `564.06`
- Total tokens: input_tokens=`3222010`, output_tokens=`26446`, total_tokens=`3248456`, cached_input_tokens=`3078144`, reasoning_output_tokens=`12111`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 476.04 | 3102859 | 22509 | 3125368 | 2977920 | 10691 |
| eval | codex | gpt-5.4 | medium | Fail | 88.02 | 119151 | 3937 | 123088 | 100224 | 1420 |
| **total** |  |  |  |  | **564.06** | **3222010** | **26446** | **3248456** | **3078144** | **12111** |

