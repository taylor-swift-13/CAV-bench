# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `3306.71`
- Total tokens: input_tokens=`32337055`, output_tokens=`96305`, total_tokens=`32433360`, cached_input_tokens=`31687936`, reasoning_output_tokens=`37751`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 225.83 | 313088 | 10220 | 323308 | 265728 | 5812 |
| eval | codex | gpt-5.4 | medium | Success | 98.94 | 82059 | 3453 | 85512 | 67072 | 2200 |
| verify | codex | gpt-5.4 | medium | Fail | 2981.94 | 31941908 | 82632 | 32024540 | 31355136 | 29739 |
| **total** |  |  |  |  | **3306.71** | **32337055** | **96305** | **32433360** | **31687936** | **37751** |

