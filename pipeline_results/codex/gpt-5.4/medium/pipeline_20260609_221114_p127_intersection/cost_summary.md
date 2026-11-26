# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `403.95`
- Total tokens: input_tokens=`1010037`, output_tokens=`12408`, total_tokens=`1022445`, cached_input_tokens=`908544`, reasoning_output_tokens=`2812`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 237.64 | 743159 | 7822 | 750981 | 691968 | 1863 |
| eval | codex | gpt-5.4 | medium | Fail | 166.31 | 266878 | 4586 | 271464 | 216576 | 949 |
| **total** |  |  |  |  | **403.95** | **1010037** | **12408** | **1022445** | **908544** | **2812** |

