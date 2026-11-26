# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `537.86`
- Total tokens: input_tokens=`991011`, output_tokens=`26250`, total_tokens=`1017261`, cached_input_tokens=`897024`, reasoning_output_tokens=`19066`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 340.98 | 811892 | 16324 | 828216 | 756096 | 11798 |
| eval | codex | gpt-5.4 | medium | Fail | 196.88 | 179119 | 9926 | 189045 | 140928 | 7268 |
| **total** |  |  |  |  | **537.86** | **991011** | **26250** | **1017261** | **897024** | **19066** |

