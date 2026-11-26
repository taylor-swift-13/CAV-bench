# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `370.89`
- Total tokens: input_tokens=`1167168`, output_tokens=`16005`, total_tokens=`1183173`, reasoning_output_tokens=`5388`, cached_input_tokens=`1058688`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 310.91 | 1082110 | 13507 | 1095617 | 4631 | 987520 |
| eval | codex | gpt-5.4 | medium | Fail | 59.98 | 85058 | 2498 | 87556 | 757 | 71168 |
| **total** |  |  |  |  | **370.89** | **1167168** | **16005** | **1183173** | **5388** | **1058688** |

