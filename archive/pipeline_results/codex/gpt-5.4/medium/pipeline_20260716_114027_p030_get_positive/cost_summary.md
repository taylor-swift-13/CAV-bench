# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1484.13`
- Total tokens: input_tokens=`9326626`, output_tokens=`60771`, total_tokens=`9387397`, cached_input_tokens=`8949120`, reasoning_output_tokens=`25949`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 709.60 | 3830315 | 29041 | 3859356 | 3632768 | 13218 |
| eval | codex | gpt-5.4 | medium | Success | 102.96 | 164468 | 3507 | 167975 | 129152 | 1071 |
| verify | codex | gpt-5.4 | medium | Fail | 671.57 | 5331843 | 28223 | 5360066 | 5187200 | 11660 |
| **total** |  |  |  |  | **1484.13** | **9326626** | **60771** | **9387397** | **8949120** | **25949** |

