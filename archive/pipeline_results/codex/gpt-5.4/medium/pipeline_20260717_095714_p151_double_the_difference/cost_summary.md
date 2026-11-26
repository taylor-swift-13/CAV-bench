# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `439.89`
- Total tokens: input_tokens=`1006858`, output_tokens=`18567`, total_tokens=`1025425`, cached_input_tokens=`869120`, reasoning_output_tokens=`7993`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 331.62 | 862028 | 14195 | 876223 | 766464 | 6488 |
| eval | codex | gpt-5.4 | medium | Fail | 108.27 | 144830 | 4372 | 149202 | 102656 | 1505 |
| **total** |  |  |  |  | **439.89** | **1006858** | **18567** | **1025425** | **869120** | **7993** |

