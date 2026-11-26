# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `875.10`
- Total tokens: input_tokens=`2622397`, output_tokens=`37254`, total_tokens=`2659651`, cached_input_tokens=`2328192`, reasoning_output_tokens=`12516`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 785.15 | 2483530 | 33776 | 2517306 | 2233728 | 11522 |
| eval | codex | gpt-5.4 | medium | Fail | 89.95 | 138867 | 3478 | 142345 | 94464 | 994 |
| **total** |  |  |  |  | **875.10** | **2622397** | **37254** | **2659651** | **2328192** | **12516** |

