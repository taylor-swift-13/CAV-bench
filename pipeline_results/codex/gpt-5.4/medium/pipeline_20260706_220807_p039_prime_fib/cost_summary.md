# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1976.17`
- Total tokens: input_tokens=`10037516`, output_tokens=`86479`, total_tokens=`10123995`, reasoning_output_tokens=`47749`, cached_input_tokens=`9676928`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 534.74 | 1201593 | 21388 | 1222981 | 15094 | 1089536 |
| eval | codex | gpt-5.4 | medium | Success | 171.26 | 220653 | 8493 | 229146 | 6072 | 183680 |
| verify | codex | gpt-5.4 | medium | Fail | 1270.17 | 8615270 | 56598 | 8671868 | 26583 | 8403712 |
| **total** |  |  |  |  | **1976.17** | **10037516** | **86479** | **10123995** | **47749** | **9676928** |

