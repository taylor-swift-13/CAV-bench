# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `347.80`
- Total tokens: input_tokens=`1447072`, output_tokens=`11398`, total_tokens=`1458470`, cached_input_tokens=`1342592`, reasoning_output_tokens=`2474`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 232.40 | 1224259 | 7694 | 1231953 | 1144192 | 2015 |
| eval | codex | gpt-5.4 | medium | Fail | 115.40 | 222813 | 3704 | 226517 | 198400 | 459 |
| **total** |  |  |  |  | **347.80** | **1447072** | **11398** | **1458470** | **1342592** | **2474** |

