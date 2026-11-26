# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1625.71`
- Total tokens: input_tokens=`15455459`, output_tokens=`44803`, total_tokens=`15500262`, cached_input_tokens=`15158400`, reasoning_output_tokens=`20698`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 184.14 | 440181 | 7613 | 447794 | 373760 | 2900 |
| eval | codex | gpt-5.4 | medium | Success | 74.72 | 99043 | 2752 | 101795 | 84864 | 1042 |
| verify | codex | gpt-5.4 | medium | Fail | 1366.85 | 14916235 | 34438 | 14950673 | 14699776 | 16756 |
| **total** |  |  |  |  | **1625.71** | **15455459** | **44803** | **15500262** | **15158400** | **20698** |

