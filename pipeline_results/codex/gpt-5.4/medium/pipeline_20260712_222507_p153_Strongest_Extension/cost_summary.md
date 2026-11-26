# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `462.56`
- Total tokens: input_tokens=`1233940`, output_tokens=`20059`, total_tokens=`1253999`, reasoning_output_tokens=`10204`, cached_input_tokens=`1058560`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 346.83 | 1062175 | 15739 | 1077914 | 8468 | 929408 |
| eval | codex | gpt-5.4 | medium | Fail | 115.73 | 171765 | 4320 | 176085 | 1736 | 129152 |
| **total** |  |  |  |  | **462.56** | **1233940** | **20059** | **1253999** | **10204** | **1058560** |

