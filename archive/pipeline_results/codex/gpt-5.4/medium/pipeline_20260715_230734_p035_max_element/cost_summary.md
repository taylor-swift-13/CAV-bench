# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `920.41`
- Total tokens: input_tokens=`4070785`, output_tokens=`36870`, total_tokens=`4107655`, cached_input_tokens=`3714304`, reasoning_output_tokens=`13736`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 522.20 | 2090586 | 19096 | 2109682 | 1884544 | 6567 |
| eval | codex | gpt-5.4 | medium | Success | 107.46 | 177015 | 4119 | 181134 | 132736 | 1530 |
| verify | codex | gpt-5.4 | medium | Fail | 290.75 | 1803184 | 13655 | 1816839 | 1697024 | 5639 |
| **total** |  |  |  |  | **920.41** | **4070785** | **36870** | **4107655** | **3714304** | **13736** |

